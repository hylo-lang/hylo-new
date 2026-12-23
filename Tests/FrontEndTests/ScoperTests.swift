import FrontEnd
import Utilities
import XCTest

final class ScoperTests: XCTestCase {

  func testParent() async throws {
    let p = await Program.test.scoped()
    for a in p.select(.tag(AssociatedTypeDeclaration.self)) {
      let n = try XCTUnwrap(p.parent(containing: a).node)
      XCTAssertEqual(p.tag(of: n), .init(TraitDeclaration.self))
    }
  }

  func testVariableToBinding() async throws {
    var p = Program(forTesting: true)
    let m = p.demandModule("Main")
    _ = p[m].addSource(
      """
      enum E { case a ; case b(x: Void) }
      let (p1, p2): {Void, Void} = match E.a {
        case .b(sink let matched) { (matched, ()) }
        case .a {
          let inner: Void = ()
          (inner, ())
        }
      }
      """)
    p.assignScopes(m)

    let p1 = try XCTUnwrap(p.uniqueVariable(in: m, "p1"))
    let p2 = try XCTUnwrap(p.uniqueVariable(in: m, "p2"))
    let matched = try XCTUnwrap(p.uniqueVariable(in: m, "matched"))
    let inner = try XCTUnwrap(p.uniqueVariable(in: m, "inner"))

    // Pattern variables belong to their enclosing binding declaration.
    let outerBinding = try XCTUnwrap(p.bindingDeclaration(containing: p1))
    XCTAssertEqual(p.bindingDeclaration(containing: p2), outerBinding)

    // Pattern variables in the initializer do not belong to the enclosing binding.
    XCTAssertNil(p.bindingDeclaration(containing: matched))

    // A nested binding in the initializer owns its own variable, not the outer binding.
    let innerBinding = try XCTUnwrap(p.bindingDeclaration(containing: inner))
    XCTAssertNotEqual(innerBinding, outerBinding)
  }

}
