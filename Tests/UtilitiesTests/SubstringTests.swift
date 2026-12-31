import Utilities
import XCTest

final class SubstringTests: XCTestCase {

  func testRemoveIfPredicate() {
    let s = "abc"
    var t = s[...]
    XCTAssert(t.removeFirst(if: { (h) in h == "a" }))
    XCTAssertEqual(t, "bc")
    XCTAssertFalse(t.removeFirst(if: { (h) in h == "a" }))
    XCTAssertEqual(t, "bc")
  }

  func testRemoveIfMatches() {
    let s = "abc"
    var t = s[...]
    XCTAssert(t.removeFirst(if: "a"))
    XCTAssertEqual(t, "bc")
    XCTAssertFalse(t.removeFirst(if: "a"))
    XCTAssertEqual(t, "bc")
  }

  func testNormalizedLineEndings() {
    XCTAssertEqual("a\r\nb\r\n".normalizedLineEndings(), "a\nb\n")
    XCTAssertEqual("a\nb\rc".normalizedLineEndings(), "a\nb\rc")
    XCTAssertEqual("ab\r\ncd".dropFirst().normalizedLineEndings(), "b\ncd")
  }

  func testSans() {
    let s = "vadalma"
    let t = s.sans("a")
    XCTAssertEqual(t, "vdlm")
  }

  func testUnescaped() {
    // Escapes are replaced as many times as they occur.
    XCTAssertEqual(#"ab\0cd\0ef"#.unescaped, "ab\0cd\0ef")
    XCTAssertEqual(#"ab\tcd\tef"#.unescaped, "ab\tcd\tef")
    XCTAssertEqual(#"ab\ncd\nef"#.unescaped, "ab\ncd\nef")
    XCTAssertEqual(#"ab\rcd\ref"#.unescaped, "ab\rcd\ref")
    XCTAssertEqual(#"ab\"cd\"ef"#.unescaped, "ab\"cd\"ef")
    XCTAssertEqual(#"ab\'cd\'ef"#.unescaped, "ab\'cd\'ef")
    XCTAssertEqual(#"ab\\cd\\ef"#.unescaped, "ab\\cd\\ef")

    // Escaped `\` before an escape are preserved.
    XCTAssertEqual(#"\n\\\n\n"#.unescaped, "\n\\\n\n")

    // Invalid escapes are not modified.
    XCTAssertEqual(#"\a"#.unescaped, "\\a")
  }

}
