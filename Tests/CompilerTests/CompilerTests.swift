import Driver
import Foundation
import FrontEnd
import StandardLibrary
import HostUtilities
import Utilities
import StableCollections
import Subprocess
import SwiftyLLVM
import Testing

#if canImport(System)
import System
#else
import SystemPackage
#endif

/// `true` iff intermediate compilation artifacts shall be saved for successful tests.
private let alwaysSaveArtifacts: Bool = false

/// The driver for generated compiler tests.
///
/// This type is used as a driver to run the negative and positive tests. Its test cases are meant
/// to be defined in an extension that is generated either automatically as part of the build or by
/// manually invoking `hc-tests`.
///
/// - Note: Test assertions are expected to be issued through `FailureLog`.
@Suite
struct CompilerTests {

  private typealias Host = HostUtilities.Host

  /// The target to cross-compile test programs for, if applicable.
  private static let crossCompilationTarget = Host.environment["HYLO_TEST_TARGET"]

  /// The qemu executable running the compiled test programs, if applicable.
  ///
  /// The program's path is appended to this command. For instance, setting it to "qemu-arm" runs
  /// the test programs under qemu's user-mode emulator for 32-bit ARM.
  private static var testRunner: Executable? {
    Host.environment["HYLO_TEST_RUNNER"].map { (r) in
      r.contains("/") ? .path(.init(r)) : .name(r)
    }
  }

  /// The input of a compiler test.
  struct TestDescription {

    /// The root path of the program's sources.
    let root: URL

    /// The manifest of the test.
    let manifest: Manifest

    /// Creates an instance for the program at `location`, given as an absolute file URL string.
    init(_ location: String) throws {
      guard let r = URL(string: location), r.isFileURL else {
        throw TestFailure.invalidTestDescription("not a valid file URL: \(location)")
      }
      self.root = r
      self.manifest = try Manifest(contentsOf: root)
    }

    /// `true` iff `self` describes a package.
    var isPackage: Bool {
      root.pathExtension == "package"
    }

    /// Calls `action` on each Hylo source URL in the program described by `self`.
    func forEachSourceURL(_ action: (URL) throws -> Void) throws {
      if isPackage {
        try SourceFile.forEachURL(in: root, action)
      } else {
        try action(root)
      }
    }

    /// Returns the location where save test-case level observations with `tag` are written.
    ///
    /// Package-based tests save observations at "<package-root>/<tag>.observed" while single-file
    /// tests save observations at "<source-file>.<tag>.observed".
    ///
    /// - Requires: `tag` is a valid file name on all supported operating systems.
    func testCaseLevelObservationDestination(tag: String) throws -> URL {
      if isPackage {
        root.appending(component: ".\(tag).observed")
      } else {
        root.deletingPathExtension().appendingPathExtension("\(tag).observed")
      }
    }

    /// Returns where to save the generated executable upon failure.
    func executableDestination() -> URL {
      let suffix = Host.binaryExecutableSuffix
      let tag = ArtifactTag.executable
      if isPackage {
        return root.appending(component: ".\(tag).observed\(suffix)")
      } else {
        return root.deletingPathExtension().appendingPathExtension("\(tag).observed\(suffix)")
      }
    }

    /// Writes `contents` to the location returned by `testCaseLevelObservationDestination(tag:)`.
    ///
    /// - Requires: `tag` is a valid file name on all supported operating systems.
    func saveTestCaseLevelObservation(_ contents: String, tag: String) throws {
      let destination = try testCaseLevelObservationDestination(tag: tag)
      try contents.write(to: destination, atomically: true, encoding: .utf8)
    }

    /// The working directory to use when executing a compiled program.
    ///
    /// Returns the parent folder for single-file tests or the package root for package-based tests.
    var workingDirectory: URL {
      if isPackage {
        return root
      } else {
        return root.deletingLastPathComponent()
      }
    }

  }

  /// The type of a compilation artifact.
  enum ArtifactTag: String, CustomStringConvertible, Comparable {

    /// Hylo IR immediately after lowering, without any processing.
    case rawIR = "raw-ir"

    /// Hylo IR after mandatory transformation passes.
    case refinedIR = "refined-ir"

    /// LLVM IR.
    case llvmIR = "llvm-ir"

    /// The executable generated from the compiled program.
    case executable = "executable"

    /// The contents of the compiled program's standard output.
    case stdout = "stdout"

    /// The contents of the compiled program's standard error.
    case stderr = "stderr"

    /// All textual artifacts of the compilation and testing pipeline.
    static var allTextual: [ArtifactTag] {
      [.rawIR, .refinedIR, .llvmIR, .stdout]
    }

    /// The minimum stage of compilation to produce this artifact.
    var minimumStage: Manifest.Stage {
      switch self {
      case .rawIR: .lowering
      case .refinedIR: .lowering
      case .llvmIR: .llvm
      case .executable: .execution
      case .stdout: .execution
      case .stderr: .execution
      }
    }

    /// The textual description of `self`.
    var description: String { rawValue }

    /// The order of `self` among all artifact tags, which is used to sort them.
    var order: Int {
      switch self {
      case .rawIR: 0
      case .refinedIR: 1
      case .llvmIR: 2
      case .executable: 3
      case .stdout: 4
      case .stderr: 5
      }
    }

    /// Returns true iff `l` is ordered before `r`.
    static func < (l: CompilerTests.ArtifactTag, r: CompilerTests.ArtifactTag) -> Bool {
      l.order < r.order
    }

  }

  /// The intermediate artifacts of a module's compilation and testing.
  ///
  /// Members shall be set after the corresponding stage is completed.
  private struct Artifacts {

    /// The textual artifacts of the compilation and testing pipeline, keyed by their tag.
    private(set) var textual = SortedDictionary<ArtifactTag, String>()

    /// The URL of the generated executable residing in a temporary directory, if any.
    ///
    /// The executable is copied to the test case destination if the compiler could produce one but
    /// the test failed.
    var executable: URL?

    /// Saves the artifacts into test-case-level observation files of `test`.
    func save(into test: TestDescription) throws {
      for (tag, artifact) in textual {
        try test.saveTestCaseLevelObservation(artifact, tag: tag.rawValue)
      }

      if let a: URL = executable {
        try? FileManager.default.removeItem(at: test.executableDestination())
        try FileManager.default.copyItem(at: a, to: test.executableDestination())
      }
    }

    /// Records the textual `artifact` as the artifact tagged `tag`.
    mutating func record(_ artifact: String, for tag: ArtifactTag) {
      textual[tag] = artifact
    }

  }

  /// The result of a successful compilation.
  private struct CompilationResult: ~Copyable {

    /// The test case that has been executed.
    let testCase: TestDescription

    /// The driver used to compile the test program.
    let driver: Driver

    /// The main module being compiled.
    let module: FrontEnd.Module.ID

    /// The expected diagnostics for each source file.
    let expectedDiagnostics: [FileName: String]

    /// The intermediate compilation artifacts.
    var artifacts: Artifacts

  }

  /// An error thrown to signal test failure with given reason.
  private enum TestFailure: Error, CustomStringConvertible {

    /// The test failed because an executable could not be located.
    case missingExecutableOutput

    /// The test failed because of a compilation error.
    case compilationError(String)

    /// The test failed because its description was invalid.
    case invalidTestDescription(String)

    /// A textual description of the error.
    var description: String {
      switch self {
      case .missingExecutableOutput:
        return "missing executable output"
      case .compilationError(let m):
        return "compilation failure: \(m)"
      case .invalidTestDescription(let m):
        return "invalid test description: \(m)"
      }
    }

  }


  /// The record of any test failures during a CompilerTest.
  ///
  /// CompilerTest's assertions are required to report issues through this interface.
  struct FailureLog: ~Copyable {

    /// `true` iff an issue has been recorded through `self`.
    private(set) var failed = false

    /// Records an issue described by `message`.
    mutating func fail(
      _ message: String, sourceLocation: SourceLocation = #_sourceLocation
    ) {
      failed = true
      Issue.record(Comment(rawValue: message), sourceLocation: sourceLocation)
    }

    /// Records an issue described by `message` iff `condition` is `false`.
    mutating func expect(
      _ condition: Bool, _ message: @autoclosure () -> String,
      sourceLocation: SourceLocation = #_sourceLocation
    ) {
      if !condition {
        failed = true
        #expect(condition, Comment(rawValue: message()), sourceLocation: sourceLocation)
      }
    }

    /// Records an issue described by `message` iff `observed` is not equal to `expected`.
    mutating func expectEqual<T: Equatable>(
      _ observed: T, _ expected: T, _ message: @autoclosure () -> String,
      sourceLocation: SourceLocation = #_sourceLocation
    ) {
      if observed != expected {
        failed = true
        #expect(observed == expected, Comment(rawValue: message()), sourceLocation: sourceLocation)
      }
    }

  }

  /// Compiles and runs `input` expecting no compilation error.
  func positive(_ input: TestDescription) async throws {
    await loggingSourceOnFailure(root: input.root) { (log) in
      // Compile the input up until the specified stage.
      let o = input.manifest.optimizations != .none
      var r = try await compile(input, withOptimizations: o, reportingFailuresTo: &log)
      try assertSansError(r.driver.program)

      // Should an executable be tested?
      if input.manifest.stage == .execution {
        // Run the program.
        let e = try #require(r.artifacts.executable)
        let execution = try await execute(e, workingDirectory: input.workingDirectory)
        r.artifacts.record(execution.standardOutput, for: .stdout)
        r.artifacts.record(execution.standardError, for: .stderr)

        // Check its exit status.
        if input.manifest.shouldTrap {
          log.expect(execution.isAbnormalFailure, "program did not trap")
        } else {
          assertExitStatus(execution, describedBy: input, reportingFailuresTo: &log)
        }

        // Check the contents of its standard output and error.
        assertOutputs(execution, describedBy: input, reportingFailuresTo: &log)
      }

      if log.failed || alwaysSaveArtifacts { try r.artifacts.save(into: input) }
    }
  }

  /// Compiles `input` expecting at least one compilation error.
  func negative(_ input: TestDescription) async throws {
    await loggingSourceOnFailure(root: input.root) { (log) in
      let r = try await compile(input, withOptimizations: false, reportingFailuresTo: &log)
      let m = "program compiled but an error was expected.\nSource: \(input.root.path)\n"
      log.expect(r.driver.program.containsError, m)
      assertExpectations(r.expectedDiagnostics, r.driver.program.diagnostics,
        reportingFailuresTo: &log)

      if log.failed || alwaysSaveArtifacts { try r.artifacts.save(into: input) }
    }
  }

  /// Executes `action` with a fresh failure log, and logs the test case's `root` on test failure
  /// for easier diagnosis.
  ///
  /// Also logs and catches any error thrown by `action`, failing the test case.
  private func loggingSourceOnFailure(
    root: URL, _ action: (inout FailureLog) async throws -> Void
  ) async {
    var log = FailureLog()
    do {
      try await action(&log)
      if log.failed {
        log.fail("\nSource: \(root.path)\n")
      }
    } catch let e {
      log.fail("\(e)\nSource: \(root.path)\n")
    }
  }

  /// Compiles `input` and returns the resulting artifacts.
  private func compile(
    _ input: TestDescription, withOptimizations optimized: Bool,
    reportingFailuresTo log: inout FailureLog
  ) async throws -> CompilationResult {
    var driver = if let t = CompilerTests.crossCompilationTarget {
      try Driver(targetSpecification: .init(target: .init(t), cpu: "", features: ""))
    } else {
      try Driver(targetSpecification: .native())
    }

    if input.manifest.requiresStandardLibrary {
      try await driver.installCachedStandardLibrary()
    }

    let m = driver.program.demandModule(.init("Test"))
    if input.manifest.requiresStandardLibrary {
      driver.program[m].addDependency(Module.standardLibraryName)
    }

    let (cSources, expectedDiagnostics) = try collectSources(input: input, m: &driver.program[m])

    var artifacts = Artifacts()
    do {
      try await compile(
        m, until: input.manifest.stage, using: &driver, withCSources: cSources,
        accumulatingArtifactsInto: &artifacts,
        expectedArtifacts: input.manifest.artifactExpectations, reportingFailuresTo: &log)
    } catch let e {
      try artifacts.save(into: input)
      throw e
    }

    return .init(
      testCase: input,
      driver: driver,
      module: m,
      expectedDiagnostics: expectedDiagnostics,
      artifacts: artifacts)
  }

  /// Collects the Hylo sources into `m`, and returns the C sources and expected diagnostics per
  /// Hylo source file.
  func collectSources(
    input: TestDescription, m: inout FrontEnd.Module
  ) throws -> (cSources: [URL], expectedDiagnostics: [FileName: String]) {
    var expectedDiagnostics: [FileName: String] = [:]
    var cSources: [URL] = []

    func addHyloSourceFile(at u: URL) throws {
      let source = try SourceFile(contentsOf: u)
      m.addSource(source)

      let v = u.deletingPathExtension().appendingPathExtension("diagnostics.expected")
      let expected = try? String(contentsOf: v, encoding: .utf8)
      expectedDiagnostics[source.name] = expected
    }

    if input.isPackage {
      let items = FileManager.default.enumerator(
        at: input.root,
        includingPropertiesForKeys: [.isRegularFileKey],
        options: [.skipsHiddenFiles, .skipsPackageDescendants])!

      for case let u as URL in items {
        if u.pathExtension == "hylo" {
          try addHyloSourceFile(at: u)
        } else if u.pathExtension == "c" {
          cSources.append(u)
        }
      }
    } else {
      try addHyloSourceFile(at: input.root)
    }

    return (cSources, expectedDiagnostics)
  }

  /// Compiles `m`, which is a module whose source have been parsed with `driver`, until `stage`,
  /// adding compilation artifacts to `artifacts`.
  private func compile(
    _ m: FrontEnd.Module.ID, until stage: Manifest.Stage, using driver: inout Driver,
    withCSources cSources: [URL], accumulatingArtifactsInto artifacts: inout Artifacts,
    expectedArtifacts: SortedDictionary<ArtifactTag, String>,
    reportingFailuresTo log: inout FailureLog
  ) async throws {
    // Exit if there are parsing errors or if the stage is set to `parsing`.
    if driver.program[m].containsError || (stage == .parsing) { return }

    // Semantic analysis.
    if await driver.assignScopes(of: m).containsError { return }
    if await driver.assignTypes(of: m).containsError { return }
    if stage == .typing { return }

    // IR Lowering.
    let l = await driver.lower(m)
    if l.containsError { return }
    let rawIR = driver.program.show(driver.program[m].ir)
    artifacts.record(rawIR, for: .rawIR)
    assertArtifact(.rawIR, expected: expectedArtifacts[.rawIR], observed: rawIR,
      reportingFailuresTo: &log)

    // IR Transformation passes.
    let t = await driver.applyTransformationPasses(m)
    if t.containsError { return }
    let refinedIR = driver.program.show(driver.program[m].ir)
    artifacts.record(refinedIR, for: .refinedIR)
    assertArtifact(.refinedIR, expected: expectedArtifacts[.refinedIR],
      observed: refinedIR, reportingFailuresTo: &log)
    if stage == .lowering { return }

    // LLVM Lowering.
    if (try driver.compileToLLVM(m)).containsError { return }
    let llvmIR = driver.llvmIR(of: m)
    artifacts.record(llvmIR, for: .llvmIR)

    // Skip the expectation checks during cross-compilation due to target-dependent sizes.
    if Self.crossCompilationTarget == nil {
      assertArtifact(
        .llvmIR, expected: expectedArtifacts[.llvmIR], observed: llvmIR, reportingFailuresTo: &log)
    }
    if stage == .llvm { return }

    if stage == .execution {
      let outputDirectory = try FileManager.default.createUniqueTemporaryDirectory()

      var objects = try driver.generateObjects(modules: [m], inDirectory: outputDirectory)
      try await objects.append(driver.cachedStandardLibraryArtifacts().library)
      try await objects.append(driver.cachedStandardLibraryArtifacts().shims)
      try await objects.append(
        contentsOf: driver.generateObjects(cSources: cSources, inDirectory: outputDirectory))

      let executable = outputDirectory.appendingPathComponent(driver.program[m].name)
      try await driver.linkExecutable(from: objects, writingTo: executable)
      artifacts.executable = executable
    }
  }

  /// Runs `executable` in the working directory `w`.
  private func execute(
    _ executable: URL, workingDirectory w: URL
  ) async throws -> ExecutionReport {
    if let q = Self.testRunner {
      return try await executeSubprocess(q, arguments: [executable.path], workingDirectory: w)
    } else {
      return try await executeSubprocess(.path(executable), workingDirectory: w)
    }
  }

  /// Asserts that the `observed` artifact tagged `tag` matches `expected`, if present.
  private func assertArtifact(
    _ tag: ArtifactTag, expected: String?, observed: String,
    reportingFailuresTo log: inout FailureLog
  ) {
    guard let e = expected else { return }

    for c in IRMatching.comparisons(expected: e, observed: observed) {
      guard let o = c.observed else {
        log.fail("No section in observed \(tag) matches:\n```\(c.expected)```\n")
        continue
      }

      log.expectEqual(
        o, c.expected,
        "\(tag) did not meet expectations (function-local names renumbered by first appearance).")
    }
  }

  /// Asserts that the expected `diagnostics` of each source file in `expectations` match those
  /// obtained during compilation.
  private func assertExpectations<T: Collection<Diagnostic>>(
    _ expectations: [FileName: String], _ diagnostics: T, reportingFailuresTo log: inout FailureLog
  ) {
    if expectations.isEmpty { return }

    let root = URL(filePath: #filePath).deletingLastPathComponent()
    let observations: [FileName: [Diagnostic]] = .init(
      grouping: diagnostics, by: \.site.source.name)

    var report = ""
    for (n, e) in expectations {
      var o = ""
      for d in observations[n, default: []].sorted() {
        d.render(into: &o, showingPaths: .relative(to: root), style: .unstyled)
      }

      let lhs = e.split(whereSeparator: \.isNewline)
      let rhs = o.split(whereSeparator: \.isNewline)
      let delta = lhs.difference(from: rhs).inferringMoves()

      if !delta.isEmpty {
        report.write(Self.explain(difference: delta, relativeTo: lhs, named: n))

        guard case .local(let u) = n else { continue }
        let v = u.deletingPathExtension().appendingPathExtension("diagnostics.observed")
        try? o.write(to: v, atomically: true, encoding: .utf8)
      }
    }

    if !report.isEmpty {
      log.fail("observed output doesn't match expectation:\n" + report)
    }
  }

  /// Asserts that `program` does not contain any error.
  private func assertSansError(_ program: Program) throws {
    if !program.containsError { return }

    let root = URL(filePath: #filePath).deletingLastPathComponent()
    let observations: [FileName: [Diagnostic]] = .init(
      grouping: program.diagnostics, by: \.site.source.name)

    var report = "program contains one or more errors:\n"
    for (n, e) in observations.sorted(by: { (a, b) in a.key.lexicographicallyPrecedes(b.key) }) {
      var o = ""
      for d in e.sorted() {
        d.render(into: &o, showingPaths: .relative(to: root), style: .unstyled)
        if case .local(let u) = n {
          let v = u.deletingPathExtension().appendingPathExtension("diagnostics.observed")
          try? o.write(to: v, atomically: true, encoding: .utf8)
        }
      }
      report.write(o)
    }
    throw TestFailure.compilationError(report)
  }

  /// Asserts that the exit code of `observed` matches the one described by `input`.
  private func assertExitStatus(
    _ observed: ExecutionReport, describedBy input: TestDescription,
    reportingFailuresTo log: inout FailureLog
  ) {
    log.expectEqual(
      observed.exitCode, input.manifest.exitStatus,
      "mismatched exit code.\n\(observed.details(reportingAt: input.root))")
  }

  /// Asserts that the contents of the standard output and error of `observed` match the contents
  /// described by `input`.
  private func assertOutputs(
    _ observed: ExecutionReport, describedBy input: TestDescription,
    reportingFailuresTo log: inout FailureLog
  ) {
    if let expected = input.manifest.artifactExpectations[.stdout] {
      let o = observed.standardOutput.normalizedLineEndings()
      let e = expected.normalizedLineEndings()
      log.expectEqual(o, e, "mismatched standard output")
    }
    if let expected = input.manifest.artifactExpectations[.stderr] {
      let o = observed.standardOutput.normalizedLineEndings()
      let e = expected.normalizedLineEndings()
      log.expectEqual(o, e, "mismatched standard error")
    }
  }

  /// Returns a message explaining `delta`, which is the result of comparing `expectation` to some
  /// observed result.
  private static func explain(
    difference delta: CollectionDifference<String.SubSequence>,
    relativeTo expectation: [Substring], named name: FileName
  ) -> String {
    var patch: [[(Character, Substring)]] = []

    for change in delta {
      switch change {
      case .insert(let i, let line, _):
        while patch.count <= i { patch.append([]) }
        patch[i].append(("+", line))
      case .remove(let i, let line, _):
        while patch.count <= i { patch.append([]) }
        patch[i].append(("-", line))
      }
    }

    var report = "\n> \(name)"

    for i in patch.indices {
      if patch[i].isEmpty && (i < expectation.count) {
        report.write("\n \(expectation[i])")
      } else {
        for (m, line) in patch[i] { report.write("\n\(m)\(line)") }
      }
    }

    return report
  }

}

extension ExecutionReport {

  /// Returns a description of `self`, which is the result of running `testCase`.
  fileprivate func details(reportingAt testCase: URL) -> String {
    """
    source: \(testCase.path)
    status: \(terminationStatus)

    stdout:
    \(standardOutput)

    stderr:
    \(standardError)
    """
  }

}
