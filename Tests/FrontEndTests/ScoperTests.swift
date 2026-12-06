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

    func variable(_ n: String) throws -> VariableDeclaration.ID {
      let v = p.select(from: m, .and(.tag(VariableDeclaration.self), .name(.init(identifier: n))))
      return try XCTUnwrap(p.cast(XCTUnwrap(v.uniqueElement), to: VariableDeclaration.self))
    }

    // Pattern variables belong to their enclosing binding declaration.
    let outer = try XCTUnwrap(p.bindingDeclaration(containing: variable("p1")))
    XCTAssertEqual(p.bindingDeclaration(containing: try variable("p2")), outer)

    // Pattern variables in the initializer do not belong to the enclosing binding.
    XCTAssertNil(p.bindingDeclaration(containing: try variable("matched")))

    // A nested binding in the initializer owns its own variable, not the outer binding.
    let inner = try XCTUnwrap(p.bindingDeclaration(containing: variable("inner")))
    XCTAssertNotEqual(inner, outer)
  }

}
