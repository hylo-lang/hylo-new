import FoundationShim
import FrontEnd
import Utilities

/// An error reported by the front-end smoke test.
private struct SmokeTestError: Error, CustomStringConvertible {

  /// The error message.
  let description: String

}

/// A minimal test runner verifying that the compiler's front-end works.
///
/// This is needed in the WASM target, where XCTest is not available.
///
/// Argument: the path of a directory containing the standard library's sources.
@main
struct FrontEndSmokeTest {

  static func main() throws {
    guard CommandLine.arguments.count == 2 else {
      throw SmokeTestError(description: "usage: frontend-smoke-test <standard-library-sources>")
    }

    var p = Program(forTesting: true)

    let s = p.demandModule(Module.standardLibraryName)
    let root = URL(fileURLWithPath: CommandLine.arguments[1], isDirectory: true)
    try SourceFile.forEach(in: root) { (f) in
      _ = p[s].addSource(f)
    }

    let m = p.demandModule(.init("Test"))
    p[m].addDependency(Module.standardLibraryName)
    _ = p[m].addSource(
      """
      fun use<T>(x: T) {}

      public fun main() {
        var x = 40
        &x = x + 2
        use(x == 42)
      }
      """)

    for m in p.moduleIdentities {
      p.assignScopes(m)
    }
    for m in p.moduleIdentities {
      p.assignTypes(m, loggingInferenceWhere: nil)
    }
    for m in p.moduleIdentities {
      p.applyTransformationPasses(m)
    }

    let ds = Array(p.diagnostics)
    if !ds.isEmpty {
      throw SmokeTestError(
        description:
          "FAILURE: \(ds.count) diagnostic(s) reported: \(ds.descriptions(joinedBy: "\n"))")
    }
  }

}
