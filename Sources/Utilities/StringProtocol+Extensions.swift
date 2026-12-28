/// A map from a character to its corresponding escape symbol.
private let escapes: [Character: Character] = [
  #"0"#: "\0",
  #"t"#: "\t",
  #"n"#: "\n",
  #"r"#: "\r",
  #"""#: "\"",
  #"'"#: "\'",
  #"\"#: "\\",
]

extension StringProtocol {

  /// `self` with each line prefixed by two spaces.
  public var indented: String {
    (self.split(whereSeparator: \.isNewline) as [SubSequence])
      .map({ (line) in "  " + line })
      .joined(separator: "\n")
  }

  /// `true` iff the first (resp. last) character of `self` is "(" (resp. ")").
  public var isParenthesized: Bool {
    (self.first == "(") && (self.last == ")")
  }

  /// Returns the indices of the start of each line, in order.
  public func lineBoundaries() -> [Index] {
    var r = [startIndex]
    var remainder = self[...]
    while !remainder.isEmpty, let i = remainder.firstIndex(where: \.isNewline) {
      let j = index(after: i)
      r.append(j)
      remainder = remainder[j...]
    }
    return r
  }

  /// Returns `self` with each occurrence of `c` removed.
  public func sans(_ c: Character) -> String {
    .init(filter({ (a) in a != c }))
  }

  /// Returns `self` with unix-style line endings.
  public func normalizedLineEndings() -> String {
    String(self).replacing("\r\n", with: "\n")  // Windows
  }

  /// `self` in which escaped sequences have been replaced by the characters that they represent.
  public var unescaped: String {
    let escape: Character = "\\"
    var result = ""
    var rest = startIndex
    while let i = self[rest...].firstIndex(of: escape) {
      let j = index(after: i)
      if (j != endIndex), let e = escapes[self[j]] {
        result.append(contentsOf: self[rest ..< i])
        result.append(e)
        rest = index(after: j)
      } else {
        result.append(contentsOf: self[rest ..< j])
        rest = j
      }
    }
    result.append(contentsOf: self[rest ..< endIndex])
    return result
  }

}

extension StringProtocol where SubSequence == Substring {

  /// Returns the longest prefix of `self` that doesn't contain a newline.
  public var firstLine: Substring {
    prefix(while: { (c) in !c.isNewline })
  }

}

extension Substring {

  /// Returns `true` and removes the first element in `self` if it satisfies `predicate`.
  /// Otherwise, returns `false`.
  ///
  /// - Complexity: O(1).
  public mutating func removeFirst(if predicate: (Character) -> Bool) -> Bool {
    if let h = first, predicate(h) {
      removeFirst()
      return true
    } else {
      return false
    }
  }

  /// Returns `true` and removes the first element in `self` if it is equal to `pattern`.
  /// Otherwise, returns `false`.
  ///
  /// - Complexity: O(1).
  public mutating func removeFirst(if pattern: Character) -> Bool {
    if first == pattern {
      removeFirst()
      return true
    } else {
      return false
    }
  }

}

extension String.StringInterpolation {

  /// Appends the string descriptions of the elements in `list` separated by `separator`.
  public mutating func appendInterpolation<L: Sequence>(
    list: L, joinedBy separator: String = ", "
  ) {
    appendLiteral(list.descriptions(joinedBy: separator))
  }

}

extension Character {

  /// Returns `true` iff `self` is the escape character.
  fileprivate var isEscape: Bool {
    self == "\\"
  }

}
