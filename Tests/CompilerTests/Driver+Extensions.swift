import Driver
import Foundation
import FrontEnd
import SwiftyLLVM
import Testing
import HostUtilities
import Utilities

/// A cache containing standard library definitions and compiled artifacts.
internal actor StandardLibraryCache {

  /// Artifacts of the standard library.
  internal struct Artifacts: Sendable {

    /// A program containing just the standard library.
    internal let program: Program

    /// The standard library compiled as an object file.
    internal let library: URL

    /// The standard library shims compiled as an object file.
    internal let shims: URL

  }

  /// The shared instance.
  fileprivate static let shared = StandardLibraryCache()

  /// A key composed of a relocation model and a target.
  private typealias Key = Pair<RelocationModel, TargetSpecification>

  /// The possibly ongoing compilations of artifacts.
  private var tasks: [Key: Task<Artifacts, any Swift.Error>] = [:]

  /// Returns standard library artifacts compiled for the given target and relocation model, using
  /// `moduleCachePath` to locate cached module data from past runs.
  fileprivate func artifacts(
    target: TargetSpecification, relocation: RelocationModel, moduleCachePath: URL?
  ) async throws -> Artifacts {
    let k = Key(relocation, target)
    if let t = tasks[k] {
      return try await t.value
    }

    // The task is registered before this method suspends so that concurrent callers await the
    // same compilation instead of starting their own.
    let t = Task {
      let temporary = try FileManager.default.createUniqueTemporaryDirectory()
      var driver = Driver(
        moduleCachePath: moduleCachePath,
        targetSpecification: target,
        optimization: .default,
        relocation: relocation)

      #if os(Windows)
      print("KOALA 0 - \(driver.codeModel) | \(driver.target)")
      #endif

      #if os(Windows)
      print("KOALA 1")
      #endif

      // Compile the standard library.
      let m = try await driver.loadStandardLibrary()
      let library = driver.objectFile(module: m, inDirectory: temporary)

      #if os(Windows)
      print("KOALA 2")
      #endif

      try driver.compileToLLVM(m)

      #if os(Windows)
      print("KOALA 3")
      #endif

      try driver.generateObject(module: m, writingTo: library)

      #if os(Windows)
      print("KOALA 4")
      #endif

      // Compile the standard library shims.
      let shims = temporary.appendingPathComponent("shims.o", isDirectory: false)
      try await driver.generateObject(
        cSource: Driver.standardLibraryCShim, writingTo: shims)

      #if os(Windows)
      print("KOALA 5")
      #endif

      return Artifacts(program: driver.program, library: library, shims: shims)
    }

    tasks[k] = t
    return try await t.value
  }

}

extension Driver {

  /// Returns cached standard library artifacts.
  internal func cachedStandardLibraryArtifacts() async throws -> StandardLibraryCache.Artifacts {
    try await StandardLibraryCache.shared.artifacts(
      target: target,
      relocation: relocation,
      moduleCachePath: sharedModuleCachePath())
  }

  /// Replaces the `program` of `self` with the process-wide cache of the standard library.
  internal mutating func installCachedStandardLibrary() async throws {
    try await installStandardLibrary(compiledIn: cachedStandardLibraryArtifacts().program)
  }

}

/// A suite trait that initializes the process-wide standard library cache before any test in the
/// suite starts, so that the setup time is excluded from individual test timings.
struct StandardLibraryWarmup: SuiteTrait, TestScoping {

  /// Initializes the shared standard library caches, then executes the test suite.
  func provideScope(
    for test: Test, testCase: Test.Case?, performing testSuite: @Sendable () async throws -> Void
  ) async throws {
    // _ = try await sharedStandardLibrary.value
    try await testSuite()
  }

}

extension Testing.Trait where Self == StandardLibraryWarmup {

  /// A trait that initializes the standard library cache before any test in the suite starts.
  static var standardLibraryWarmup: Self { Self() }

}

/// Returns a stable folder for caching compilation artifacts, persistent across test runs
/// with the same compiler.
private func sharedModuleCachePath() throws -> URL {
  let root = URL(filePath: #filePath)
    .deletingLastPathComponent()
    .deletingLastPathComponent()
    .deletingLastPathComponent()
    .appending(components: ".build", "hylo-test-module-cache")
  let key = try compilerFingerprint()
  let path = root.appending(component: key)

  let m = FileManager.default
  try m.createDirectory(at: path, withIntermediateDirectories: true)

  // Remove caches left by other compiler builds.
  if let entries = try? m.contentsOfDirectory(at: root, includingPropertiesForKeys: nil) {
    for e in entries where e.lastPathComponent != key {
      try? m.removeItem(at: e)
    }
  }

  return path
}

/// Returns a fingerprint of the compiler under test, derived from the `hc` executable built
/// alongside the test bundle.
///
/// The fingerprint captures the executable's path, last modification time, and file size. Unlike
/// the test binary—which all test targets link into—`hc` is relinked only when the compiler's
/// code changes, so the fingerprint is stable across edits to test code.
private func compilerFingerprint() throws -> String {
  let binary = try compilerBinary()
  let a = try FileManager.default.attributesOfItem(atPath: binary.path)
  guard let d = a[.modificationDate] as? Date, let s = a[.size] as? NSNumber else {
    throw TestEnvironmentError("no modification date or size for '\(binary.path)'")
  }

  var h = FNV1.native()
  h.combine(binary.path)
  h.combine(d.timeIntervalSince1970.bitPattern)
  h.combine(s.uint64Value)
  return String(UInt(bitPattern: h.state), radix: 16)
}

/// Returns the path of the `hc` executable in the build folder containing the test bundle.
private func compilerBinary() throws -> URL {
  // On Linux the test binary sits directly in the build folder; on macOS it is nested inside an
  // .xctest bundle, hence the upward search.
  var d = currentBinary().deletingLastPathComponent()
  for _ in 0 ..< 4 {
    let c = d.appending(component: "hc" + Host.binaryExecutableSuffix)
    if FileManager.default.isExecutableFile(atPath: c.path) { return c }
    d = d.deletingLastPathComponent()
  }
  throw TestEnvironmentError(
    "no 'hc' executable found next to '\(currentBinary().path)'; run the tests with 'swift test'")
}

/// Returns the path to the binary in which this code is running.
private func currentBinary() -> URL {
  Bundle(for: BundleToken.self).executableURL ??
    URL(fileURLWithPath: Swift.CommandLine.arguments[0])
}

/// A token used to locate the bundle containing the test.
private final class BundleToken {}

/// An error indicating that the environment running the tests is not set up as expected.
private struct TestEnvironmentError: Error, CustomStringConvertible {

  /// A description of the defect.
  let description: String

  /// Creates an instance with the given description.
  init(_ description: String) {
    self.description = description
  }

}
