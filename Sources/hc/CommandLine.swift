import Algorithms
import ArgumentParser
import Driver
import Foundation
import FrontEnd
import SwiftyLLVM
import HostUtilities
import Utilities
import StandardLibrary

/// Disambiguate FrontEnd.Module from SwiftyLLVM.Module.
private typealias Module = FrontEnd.Module

/// The top-level command of `hc`.
@main struct CommandLine: AsyncParsableCommand {

  /// Configuration for this command.
  public static let configuration = CommandConfiguration(commandName: "hc", version: hyloVersion)

  /// The linker's library search path.
  @Option(
    name: [.customShort("L")],
    help: ArgumentHelp(
      "Add a directory to the linker's search path.",
      valueName: "path"),
    transform: URL.init(fileURLWithPath:))
  private var librarySearchPath: [URL] = []

  /// The paths at which imported module archives (`.hylomodule`) may be found.
  @Option(
    name: [.customLong("module-search-path")],
    help: ArgumentHelp(
      "Add a directory to the module search path, where imported module archives are found.",
      valueName: "path"),
    transform: URL.init(fileURLWithPath:))
  private var moduleSearchPath: [URL] = []

  /// The path containing cached module data.
  @Option(
    name: [.customLong("module-cache")],
    help: ArgumentHelp(
      """
      Specify the module cache path (default: a 'hylo' directory in \
      $\(CommandLine.defaultCacheRootVariable) or the user's caches directory).
      """,
      valueName: "path"),
    transform: URL.init(fileURLWithPath:))
  private var moduleCachePath: URL?

  /// The target triple, or nil for the host machine's triple.
  @Option(
    name: [.customLong("target")],
    help: ArgumentHelp(
      "Target triple (default: host).",
      valueName: "triple"))
  private var targetTriple: String?

  /// The target CPU name: "native" for host, "generic" for baseline, or an explicit name.
  @Option(
    name: [.customLong("cpu")],
    help: ArgumentHelp(
      """
      Target CPU: native, generic, or an explicit name \
      (default: native for host, generic for cross).
      """,
      valueName: "cpu"))
  private var targetCPU: String?

  /// The target CPU feature string: "native" for host, or an explicit "+feat,-feat" string.
  @Option(
    name: [.customLong("cpu-features")],
    help: ArgumentHelp(
      """
      CPU features: native, or an explicit feature string \
      (default: native for host, none for cross).
      """,
      valueName: "features"))
  private var targetCPUFeatures: String?

  /// `true` iff optimizations are enabled.
  @Flag(
    name: [.customShort("O")],
    help: "Enable all optimizations.")
  private var optimized: Bool = false

  /// The relocation model for code generation.
  @Option(
    name: [.customLong("relocation-model")],
    help: "Relocation model (default: pic on Linux).")
  private var relocationModel: RelocationModel?

  /// The code model for code generation.
  @Option(
    name: [.customLong("code-model")],
    help: "Code model (default: target decides).")
  private var codeModel: CodeModel?

  /// `true` iff the driver should not read/write modules from/to the cache.
  @Flag(help: "Disable caching.")
  private var noCaching: Bool = false

  /// `true` iff the driver should not load the standard library.
  @Flag(
    name: [.customLong("no-std")],
    help: "Do not load the standard library")
  private var noStandardLibrary: Bool = false

  /// `true` iff the compiler should print the standard library's root and exit.
  @Flag(
    name: [.customLong("print-stdlib-root")],
    help: "Print the path of the standard library's root directory and exit.")
  private var printStandardLibraryRoot: Bool = false

  /// The kind of output that should be produced by the compiler.
  @Option(
    name: [.customLong("emit")],
    help: ArgumentHelp(
      "Produce the specified output: \(OutputType.allValueStrings.joined(separator: ", ")).",
      valueName: "output-type"))
  private var outputType: OutputType = .binary

  /// The line at which type inference should be traced.
  @Option(
    name: [.customLong("trace-inference")],
    help: "Trace type inference")
  private var lineTracingInference: LineLocator?

  /// The name of the module being compiled, if specified explicitly.
  ///
  /// - Seealso: `effectiveModuleName`.
  @Option(
    name: [.customLong("module-name")],
    help: ArgumentHelp(
      """
      The name of the module being compiled. Defaults to the base name of the input if a single \
      source file is given, or 'Main' otherwise.
      """,
      valueName: "name"))
  private var moduleName: String?

  /// The names of the modules that are dependencies of the module being compiled.
  ///
  /// Each dependency is loaded from a `<name>.hylomodule` archive found in the module search paths.
  @Option(
    name: [.customLong("import")],
    help: ArgumentHelp(
      """
      Make the given module visible to the module being compiled. Pass this option once for each \
      dependency.
      """,
      valueName: "module"))
  private var imports: [String] = []

  /// The path at which the archive of the compiled module should be written, if any.
  @Option(
    name: [.customLong("emit-module-to")],
    help: ArgumentHelp(
      "Serializes the compiled module to <file>, so other modules can import it.",
      valueName: "file"),
    transform: URL.init(fileURLWithPath:))
  private var moduleArchiveURL: URL?

  /// The path at which the compiled module's interface hash should be written, if any.
  @Option(
    name: [.customLong("emit-module-interface-hash-to")],
    help: ArgumentHelp(
      """
      Write a hash of the module's observable interface to <file>. When unchanged, \
      build systems may skip recompiling dependents.
      """,
      valueName: "file"),
    transform: URL.init(fileURLWithPath:))
  private var writeModuleInterfaceHashAt: URL?

  /// The destination to which the result of the compilation is written.
  @Option(
    name: [.customShort("o")],
    help: ArgumentHelp(
      "Write output to <file>.",
      valueName: "file"),
    transform: URL.init(fileURLWithPath:))
  private var outputURL: URL?

  /// The configuration of the tree printer.
  @Flag(help: "Tree printer configuration")
  private var treePrinterFlags: [TreePrinterFlag] = []

  /// `true` iff verbose information about compilation should be printed to the standard output.
  @Flag(
    name: [.short, .long],
    help: "Use verbose output.")
  private var verbose: Bool = false

  /// The input files and directories passed to the command.
  @Argument(transform: URL.init(fileURLWithPath:))
  private var inputs: [URL] = []

  /// Creates a new instance with default options.
  public init() {}

  /// Checks that the parsed arguments form a consistent configuration.
  public func validate() throws {
    if (inputs.isEmpty && !printStandardLibraryRoot){
      throw ValidationError("expected argument")
    }
    if (moduleArchiveURL != nil) && !outputType.supportsModuleEmission {
      throw ValidationError(
        "'--emit-module-to' cannot be used with '--emit \(outputType.rawValue)'")
    }
    if (writeModuleInterfaceHashAt != nil) && !outputType.supportsModuleEmission {
      throw ValidationError(
        "'--emit-module-interface-hash-to' cannot be used with '--emit \(outputType.rawValue)'")
    }
    if !imports.isEmpty && outputType.linksDependencies {
      throw ValidationError("""
        '--import' is not yet supported with '--emit \(outputType.rawValue)'; \
        use '--emit object' and link the objects yourself
        """)
    }
    if imports.contains(effectiveModuleName) {
      throw ValidationError("module '\(effectiveModuleName)' cannot import itself")
    }
    if noCaching && (moduleCachePath != nil) {
      throw ValidationError("'--no-caching' and '--module-cache' are mutually exclusive")
    }
    if (outputURL?.relativePath == "-") && !outputType.canBeWrittenToStandardOutput {
      throw ValidationError("\(outputType.rawValue) cannot be written to the standard output.")
    }
  }

  /// Executes the command.
  public mutating func run() async throws {
    if printStandardLibraryRoot {
      print(bundledStandardLibrarySources.path)
      return
    }

    var driver = try Driver(
      moduleCachePath: noCaching ? nil : (moduleCachePath ?? defaultCachePath()),
      targetSpecification: try resolveTarget(),
      optimization: optimized ? .aggressive : .none,
      relocation: relocationModel ?? Driver.defaultRelocationModel,
      codeModel: codeModel ?? .default,
      librarySearchPath: Array(librarySearchPath.uniqued()),
      moduleSearchPath: Array(moduleSearchPath.uniqued()))

    do {
      // Load the imported modules.
      if !noStandardLibrary {
        note("load the Hylo standard library")
        let m = try await driver.loadStandardLibrary()
        if outputType == .binary {
          try driver.compileToLLVM(m)
        }
      }

      for i in imports {
        note("load imported module \(i)")
        try driver.loadArchivedModule(.init(i))
      }

      // Create a module for the product being compiled.
      let product = effectiveModuleName
      note("start compiling \(product)")
      let module = driver.program.demandModule(product)
      if !noStandardLibrary {
        driver.program[module].addDependency(Module.standardLibraryName)
      }
      for i in imports {
        driver.program[module].addDependency(.init(i))
      }

      // Compile from sources.
      let sources = try sourceFiles(recursivelyContainedIn: inputs)
      await perform("parsing", for: module, { await driver.parse(sources, into: module) })
      await perform("scoping", for: module, { await driver.assignScopes(of: module) })
      if outputType == .ast {
        try emitAst(module, in: driver.program, name: product)
        return
      }

      // Assign types to symbols and expressions.
      await perform("typing", for: module) {
        await driver.assignTypes(of: module, loggingInferenceWhere: inferenceLoggerFilter())
      }
      if outputType == .typedAST {
        try emitAst(module, in: driver.program, name: product)
        return
      }

      // Lower to IR.
      await perform("lowering", for: module) { await
        driver.lower(module)
      }
      if outputType == .rawIR {
        try emitIR(module, in: driver.program, name: product)
        return
      }

      // Apply mandatory transformations and analyses.
      await perform("normalization", for: module) {
        await driver.applyTransformationPasses(module)
      }

      try emitInterfaceHashIfNeeded(of: module, from: driver)
      try emitArchiveIfNeeded(of: module, from: driver)

      if outputType == .ir {
        try emitIR(module, in: driver.program, name: product)
        return
      }

      // Compile to LLVM.
      try await perform("code generation", for: module) {
        try driver.compileToLLVM(module)
      }
      if outputType == .llvm {
        try emitLLVM(module, from: driver, name: product)
        return
      } else if outputType == .asm {
        try write(driver.assembly(of: module), to: asmFile(product))
        return
      } else if outputType == .object {
        let f = objectFile(product)
        try driver.generateObject(module: module, writingTo: f)
        note("written \(f.path)")
        return
      }

      // Compile to machine code.
      assert(outputType == .binary)

      try await perform("generating executable", for: module) {
        try await driver.generateExecutable(from: module, writingTo: binaryFile(product))
      }
    }

    // Catch compiler failures.
    catch let e as CompilationError {
      render(e.diagnostics.elements)
      CommandLine.exit(withError: ExitCode.failure)
    }

    // Catch linker failures.
    catch let e as NonzeroExit {
      var stderr = StandardError()
      print(e.standardError, to: &stderr)
      CommandLine.exit(withError: ExitCode(e.exitCode))
    }

    /// Performs `action`, logs its duration, and exits with diagnostics if it resulted in an error.
    func perform(_ phase: String, for module: FrontEnd.Module.ID,
      _ action: () async throws -> Driver.PhaseResult) async rethrows {
      let a = try await action()
      note("\(phase) completed in \(a.elapsed.human)")
      exitOnError(driver.program[module])
    }
  }

  // MARK: - Target Machine Resolution

  /// Resolves the `--cpu` CLI option to a concrete CPU name string.
  ///
  /// - Throws: `ValidationError` iff `crossCompiling` and `targetCPU` is `"native"`.
  /// - Returns:
  ///   - "" (generic cpu) when nothing or "generic" is specified for `--cpu`;
  ///   - native CPU of the host when "native" is specified;
  ///   - the raw `--cpu` argument value otherwise.
  private func resolveCPU(crossCompiling: Bool) throws -> String {
    switch targetCPU {
    case nil, "generic":
      "" // Use generic CPU (inferred from triple)
    case "native":
      if crossCompiling {
        throw ValidationError(
          "Cannot use 'native' CPU when cross-compiling. "
          + "Use '--cpu=generic' or specify an explicit CPU name.")
      } else {
        TargetSpecification.hostCPUName
      }
    case let explicit?:
      explicit
    }
  }

  /// Resolves the `--cpu-features` CLI option to a concrete feature string.
  ///
  /// - Returns:
  ///   - "" (generic target) when nothing or "generic" is specified for `--cpu-features`;
  ///   - native CPU features of the host when "native" is specified;
  ///   - the raw `--cpu-features` argument value otherwise.
  private func resolveCPUFeatures(crossCompiling: Bool) throws -> String {
    switch targetCPUFeatures {
    case nil, "generic":
      "" // Use only generic cpu features.
    case "native":
      if crossCompiling {
        throw ValidationError(
          "Cannot use 'native' features when cross-compiling. "
          + "Use an explicit feature string or omit --cpu-features.")
      } else {
        TargetSpecification.hostCPUFeatures
      }
    case let explicit?:
      explicit
    }
  }

  /// Resolves the `--target`, `--cpu`, and `--cpu-features` CLI options into a
  /// `TargetSpecification`.
  private func resolveTarget() throws -> TargetSpecification {
    let host = try Target.host()
    let triple = try targetTriple.map(Target.init) ?? host
    let crossCompiling = triple.backend != host.backend

    return try TargetSpecification(
      target: triple,
      cpu: resolveCPU(crossCompiling: crossCompiling),
      features: resolveCPUFeatures(crossCompiling: crossCompiling))
  }

  /// Emits the AST of `module` in `program` with name `name`, using the tree printer.
  private func emitAst(
    _ module: Module.ID, in program: Program, name: Module.Name
  ) throws {
    let target = astFile(name)
    let c = treePrinterConfiguration(for: treePrinterFlags)
    let a = program.select(from: module, .satisfies({ program.parent(containing: $0).isFile }))
    let r = a.joinedString(separator: "\n") { d in program.show(d, configuration: c) }
    try write(r, to: target)
  }

  /// Emits the IR of `module` in `program` with name `name`.
  private func emitIR(
    _ module: Module.ID, in program: Program, name: Module.Name
  ) throws {
    try write(program.show(program[module].ir), to: irFile(name))
  }

  /// Emits the LLVM IR of `module` in `program` with name `name`.
  ///
  /// - Requires: `module` has been already lowered to LLVM.
  private func emitLLVM(
    _ module: Module.ID, from driver: borrowing Driver, name: Module.Name
  ) throws {
    guard let output = driver.llvmIR(of: module) else {
      unreachable("missing LLVM output")
    }
    try write(output, to: llvmFile(name))
  }

  /// Writes `content` to `url`, or to the standard output if `url` is "-".
  private func write(_ content: String, to url: URL) throws {
    if outputURL?.relativePath == "-" {
      // User wants to write to the standard output.
      print(content)
    } else {
      try content.write(to: url, atomically: true, encoding: .utf8)
      note("written \(url.path)")
    }
  }

  /// Ensures that the latest interface hash of the currently compiled module is written to disk
  /// if requested.
  ///
  /// Only rewrites the file when the content actually changes, as some build tools only track
  /// modification time.
  private func emitInterfaceHashIfNeeded(
    of module: Module.ID, from driver: borrowing Driver
  ) throws {
    guard let u = writeModuleInterfaceHashAt else { return }
    let h = try driver.moduleInterfaceHash(of: module)
    let contents = h.digits(radix: 16, width: 16) + "\n"
    let existing = try? String(contentsOf: u, encoding: .utf8)
    if existing != contents {
      try contents.write(to: u, atomically: true, encoding: .utf8)
      note("written \(u.path)")
    } else {
      note("interface hash unchanged, leaving \(u.path) untouched")
    }
  }

  /// Writes the archive of the module being compiled to the requested location, if any, so that
  /// other modules can import it.
  private func emitArchiveIfNeeded(
    of module: Module.ID, from driver: borrowing Driver
  ) throws {
    guard let u = moduleArchiveURL else { return }
    try driver.writeArchive(of: module, to: u)
    note("written \(u.path)")
  }

  /// The name of the environment variable denoting the directory in which the default module
  /// cache is created.
  ///
  /// Build systems set this variable to keep the compiler's cache inside their own workspace
  /// rather than in the user's caches directory.
  fileprivate static let defaultCacheRootVariable = "HYLO_DEFAULT_CACHE_ROOT"

  /// Returns the directory to use as the module cache when `--module-cache` is not specified,
  /// creating it if necessary.
  ///
  /// The cache is a 'hylo' directory in the root denoted by `HYLO_DEFAULT_CACHE_ROOT` if that
  /// variable is set to a non-empty value, in the user's caches directory otherwise.
  private func defaultCachePath() throws -> URL {
    let m = FileManager.default

    let base = defaultCacheRoot
      ?? m.urls(for: .cachesDirectory, in: .userDomainMask).first
      ?? m.temporaryDirectory
    let d = base.appending(path: "hylo")
    try m.createDirectory(at: d, withIntermediateDirectories: true)
    return d
  }

  /// The directory in which the default module cache should be created, as specified by the
  /// environment, or `nil` if the environment does not specify one.
  private var defaultCacheRoot: URL? {
    guard let r = ProcessInfo.processInfo.environment[Self.defaultCacheRootVariable], !r.isEmpty
    else { return nil }
    return URL(fileURLWithPath: r)
  }

  /// The name of the module being compiled.
  ///
  /// This is `--module-name` if given, the base name of the input if it is a single source file,
  /// or 'Main' otherwise.
  private var effectiveModuleName: Module.Name {
    if let n = moduleName {
      n
    } else if inputs.count == 1, !inputs[0].hasDirectoryPath {
      inputs[0].deletingPathExtension().lastPathComponent
    } else {
      "Main"
    }
  }

  /// Returns an array with all the source files in `inputs` and their subdirectories.
  private func sourceFiles(recursivelyContainedIn inputs: [URL]) throws -> [SourceFile] {
    var sources: [SourceFile] = []
    for url in inputs {
      if url.hasDirectoryPath {
        try SourceFile.forEach(in: url) { (f) in sources.append(f) }
      } else if url.pathExtension == "hylo" {
        try sources.append(SourceFile(contentsOf: url))
      } else {
        throw ValidationError("unexpected input: \(url.relativePath)")
      }
    }
    return sources
  }

  /// If `module` contains errors, renders all its diagnostics and exits with `ExitCode.failure`.
  /// Otherwise, does nothing.
  private func exitOnError(_ module: Module) {
    if module.containsError {
      render(module.diagnostics)
      CommandLine.exit(withError: ExitCode.failure)
    }
  }

  /// Renders the given diagnostics to the standard error.
  private func render<T: Sequence<Diagnostic>>(_ ds: T) {
    let s: Diagnostic.TextOutputStyle = ProcessInfo.ansiTerminalIsConnected ? .styled : .unstyled
    var o = ""
    for d in ds {
      d.render(into: &o, showingPaths: .absolute, style: s)
    }
    var stderr = StandardError()
    print(o, to: &stderr)
  }

  /// Writes `message` to the standard output iff `self.verbose` is `true`.
  private func note(_ message: @autoclosure () -> String) {
    if verbose {
      var stderr = StandardError()
      print(message(), to: &stderr)
    }
  }

  /// Returns the configuration corresponding to the given `flags`.
  private func treePrinterConfiguration(
    for flags: [TreePrinterFlag]
  ) -> TreePrinter.Configuration {
    .init(useVerboseTypes: flags.contains(.verboseTypes))
  }

  /// The type of the output files to generate.
  private enum OutputType: String, ExpressibleByArgument, CaseIterable {

    /// Abstract syntax tree before typing.
    case ast = "ast"

    /// Abstract syntax tree after typing.
    case typedAST = "typed-ast"

    /// Hylo IR before mandatory transformations.
    case rawIR = "raw-ir"

    /// Hylo IR.
    case ir = "ir"

    /// LLVM IR.
    case llvm = "llvm"

    /// Assembly.
    case asm = "asm"

    /// Object file.
    case object = "object"

    /// Executable binary.
    case binary = "binary"

    /// `true` iff the invocation may emit a module archive or interface hash, i.e. after mandatory
    /// transformations.
    var supportsModuleEmission: Bool {
      switch self {
      case .ast, .typedAST, .rawIR:
        return false
      case .ir, .llvm, .asm, .object, .binary:
        return true
      }
    }

    /// `true` iff the compiler should link dependencies of the product into the output.
    var linksDependencies: Bool {
      switch self {
      case .binary:
        return true
      case .ast, .typedAST, .rawIR, .ir, .llvm, .asm, .object:
        return false
      }
    }

    /// `true` iff the artifact can be written to the standard output when `-o -` is passed.
    var canBeWrittenToStandardOutput: Bool {
      switch self {
      case .ast, .typedAST, .rawIR, .ir, .llvm, .asm: true
      case .object, .binary: false
      }
    }

  }

  /// Given the desired name of the compiler's product, returns the file to write when "raw-ast" is
  /// selected as the output type.
  private func astFile(_ productName: Module.Name) -> URL {
    outputURL ?? URL(fileURLWithPath: productName.description + ".ast")
  }

  /// Given the desired name of the compiler's product, returns the file to write when "ir" or
  /// "raw-ir" is selected as the output type.
  private func irFile(_ productName: Module.Name) -> URL {
    outputURL ?? URL(fileURLWithPath: productName.description + ".ir")
  }

  /// Given the desired name of the compiler's product, returns the file to write when "llvm" is
  /// selected as the output type.
  private func llvmFile(_ productName: Module.Name) -> URL {
    outputURL ?? URL(fileURLWithPath: productName.description + ".ll")
  }

  /// Given the desired name of the compiler's product, returns the file to write when "asm"
  /// is selected as the output type.
  private func asmFile(_ productName: Module.Name) -> URL {
    outputURL ?? URL(fileURLWithPath: productName.description + ".s")
  }

  /// Given the desired name of the compiler's product, returns the file to write when "object" is
  /// selected as the output type.
  private func objectFile(_ productName: Module.Name) -> URL {
    outputURL ?? URL(fileURLWithPath: "\(productName).o")
  }

  /// Given the desired name of the compiler's product, returns the file to write when "binary" is
  /// selected as the output type.
  private func binaryFile(_ productName: Module.Name) -> URL {
    outputURL ?? URL(fileURLWithPath: productName.description + Host.binaryExecutableSuffix)
  }

  private func inferenceLoggerFilter() -> ((AnySyntaxIdentity, Program) -> Bool)? {
    lineTracingInference.map { (l) in
      { (n: AnySyntaxIdentity, p: Program) -> Bool in
        let s = p[n].site
        guard case .local(let u) = s.source.name else { return false }
        if u.absoluteURL.pathComponents.starts(with: l.path.pathComponents) {
          let (a, _) = s.start.lineAndOffset
          let (b, _) = s.end.lineAndOffset
          return (a + 1 <= l.line) && (l.line <= b + 1)
        } else {
          return false
        }
      }
    }
  }

  /// Tree printing flags.
  private enum TreePrinterFlag: String, EnumerableFlag {

    /// Prints a verbose representation of type trees.
    case verboseTypes = "print-verbose-types"

    static func name(for value: TreePrinterFlag) -> NameSpecification {
      .customLong(value.rawValue)
    }

  }

}

extension ProcessInfo {

  /// `true` iff the terminal supports coloring.
  fileprivate static let ansiTerminalIsConnected =
    !["", "dumb", nil].contains(processInfo.environment["TERM"])

}

extension ContinuousClock.Instant.Duration {

  /// The value of `self` in nanoseconds.
  fileprivate var ns: Int64 {
    components.seconds * 1_000_000_000 + components.attoseconds / 1_000_000_000
  }

  /// The value of `self` in microseconds.
  fileprivate var μs: Int64 { ns / 1_000 }

  /// The value of `self` in milliseconds.
  fileprivate var ms: Int64 { μs / 1_000 }

  /// A human-readable representation of `self`.
  fileprivate var human: String {
    guard abs(ns) >= 1_000 else { return "\(ns)ns" }
    guard abs(μs) >= 1_000 else { return "\(μs)μs" }
    guard abs(ms) >= 1_000 else { return "\(ms)ms" }

    // Hours, minutes and seconds.
    let s = (ms + 500) / 1_000
    return "\(s / 3_600):\((s / 60 % 60).digits(width: 2)):\((s % 60).digits(width: 2))"
  }

}
