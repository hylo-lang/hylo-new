import Algorithms
import Archivist
#if canImport(FoundationEssentials)
  import FoundationEssentials
#else
  import Foundation
#endif
import Utilities

/// A source file.
///
/// - Invariant: `name` contains an absolute path.
/// - Note: A local file name doesn't imply that the file actually exists on disk or that we can
///   re-read its contents. It might be supplied by the LSP without having the file saved.
public struct SourceFile: Hashable, Sendable {

  /// The internal representation of a source file.
  private final class Properties: Hashable, Sendable {

    /// The absolute name of the file that the source came from.
    let name: FileName

    /// The contents of the file.
    let text: String

    /// The start position of each line.
    let lineStarts: [Index]

    /// Creates an instance with the given properties.
    init(name: FileName, text: String) {
      self.name = name
      self.text = text
      self.lineStarts = text.lineBoundaries()
    }

    /// Hashes `name` into `hasher`.
    func hash(into hasher: inout Hasher) {
      hasher.combine(name)
    }

    /// Returns `true` iff `l` and `r` have the same name.
    static func == (l: SourceFile.Properties, r: SourceFile.Properties) -> Bool {
      l.name == r.name
    }

  }

  /// The properties of `self`.
  private let properties: Properties

  /// Creates a source file with given `contents`, associated with the file `n`.
  ///
  /// - Requires: `n` has a file name component.
  public init(name n: FileName, contents: String) {
    // The 0th component is `/`, followed by the real components.
    precondition(n.url.pathComponents.count >= 2)
    self.properties = .init(name: n.absolute, text: contents)
  }

  /// Creates a local source file with the contents of the file at `path`.
  public init(contentsOf path: URL) throws {
    let contents = try String(contentsOf: path, encoding: .utf8)
    self.init(name: .local(path), contents: contents)
  }

  /// Creates a virtual source file with the given `contents`.
  public init(contents: String) {
    var hasher = FNV1.native()
    hasher.combine(contents)
    self.init(
      name: .virtual(
        URL(string: "virtual:///\(String(UInt(bitPattern: hasher.state), radix: 36))")!),
      contents: contents)
  }

  /// The name of the file that the source came from.
  public var name: FileName {
    properties.name
  }

  /// The name of the source file, sans path qualification or extension.
  public var baseName: String {
    name.url.deletingPathExtension().lastPathComponent
  }

  /// The contents of the file.
  public var text: String {
    properties.text
  }

  /// Returns a hash of the source file that suitable for determining whether it has changed.
  public var fingerprint: UInt64 {
    var hasher = FNV1.native()
    hasher.combine(baseName)
    hasher.combine(text.utf8.count)
    hasher.combine(bytes: text.utf8)
    return UInt64(truncatingIfNeeded: UInt(bitPattern: hasher.state))
  }

  /// Returns a hash of the contents of `files` that suitable for determining whether one of the
  /// source files have changed.
  public static func fingerprint<S: Sequence<SourceFile>>(contentsOf files: S) -> UInt64 {
    var hasher = FNV1.native()
    for f in files.sorted(by: \.baseName) {
      hasher.combine(f.fingerprint)
    }
    return UInt64(truncatingIfNeeded: UInt(bitPattern: hasher.state))
  }

  /// The number of lines in `self`.
  public var lineCount: Int {
    properties.lineStarts.count
  }

  /// A span covering the whole contents of `self`.
  public var span: SourceSpan {
    .init(startIndex ..< endIndex, in: self)
  }

  /// Projects the contents of `self` in `span`.
  public subscript(site: SourceSpan) -> Substring {
    text[site.region]
  }

  /// The bounds of given `line`, including any trailing newline.
  public func bounds(of line: SourceLine) -> SourceSpan {
    let starts = properties.lineStarts
    let end = line.index + 1 < starts.count ? starts[line.index + 1] : text.endIndex
    return SourceSpan(starts[line.index] ..< end, in: self)
  }

  /// Returns the line containing `i`.
  ///
  /// - Requires: `i` is a valid index in `contents`.
  /// - Complexity: O(log N) where N is the number of lines in `self`.
  public func line(containing i: Index) -> SourceLine {
    SourceLine(properties.lineStarts.partitioningIndex(where: { (l) in l > i }) - 1, in: self)
  }

  /// Returns the line at 0-based index `i`.
  public func line(_ i: Int) -> SourceLine {
    SourceLine(i, in: self)
  }

  /// Returns the 0-based line and offset corresponding to `i`.
  ///
  /// Offsets are counted in Unicode extended grapheme clusters from line start.
  ///
  /// - Requires: `i` is a valid index in `contents`.
  ///
  /// - Complexity: O(log N) + O(C) where N is the number of lines in `self` and C is the returned
  ///   offset.
  func lineAndOffset(_ i: Index) -> (line: Int, offset: Int) {
    let lineNumber = line(containing: i).index
    let offset = text.distance(from: properties.lineStarts[lineNumber], to: i)
    return (lineNumber, offset)
  }

  /// Returns the 0-based line and UTF-16 offset corresponding to `i`.
  ///
  /// - Requires: `i` is a valid index in `contents`.
  ///
  /// - Complexity: O(log N) + O(C) where N is the number of lines in `self` and C is the returned
  ///   offset.
  func lineAndUTF16Offset(_ i: Index) -> LineAndUTF16Offset {
    let lineNumber = line(containing: i).index
    let offset = text.utf16.distance(from: properties.lineStarts[lineNumber], to: i)
    return LineAndUTF16Offset(line: lineNumber, offset: offset)
  }

  /// Returns the index in `text` corresponding to the 0-based `line` and `offset`.
  ///
  /// Offsets are counted in Unicode extended grapheme clusters from line start.
  ///
  /// If `line` or `offset` are out of bounds, the result is clamped to [startIndex, endIndex].
  /// Note: this means, `endIndex` may be returned, which is illegal to subscript with.
  public func index(line: Int, extendedGraphemeClusterOffset offset: Int) -> Index {
    guard line >= 0 else { return startIndex }
    guard line < lineCount else { return endIndex }

    let lineStart = properties.lineStarts[line]
    return text.index(lineStart, offsetBy: offset, limitedBy: text.endIndex) ?? endIndex
  }

  /// Returns the index in `text` corresponding to the 0-based `line` and `utf16Offset` from line
  /// start.
  ///
  /// If `line` or `utf16Offset` are out of bounds, the result is clamped to [startIndex, endIndex].
  /// Note: this means, `endIndex` may be returned, which is illegal to subscript with.
  public func index(line: Int, utf16Offset: Int) -> Index {
    guard line >= 0 else { return startIndex }
    guard line < lineCount else { return endIndex }

    let lineStart = properties.lineStarts[line]
    let utf16Line = text[lineStart...].utf16

    let e = utf16Line.index(utf16Line.startIndex, offsetBy: utf16Offset, limitedBy: endIndex)
    return e ?? endIndex
  }

  /// Calls `action` on each source file URL in `directory` having the extension `pathExtension`,
  /// skipping hidden files and the contents of hidden directories.
  public static func forEachURL(
    in directory: URL, withPathExtension pathExtension: String = "hylo",
    _ action: (URL) throws -> Void
  ) throws {
    for p in try FileManager.default.subpathsOfDirectory(atPath: directory.path)
    where p.hasSuffix(".\(pathExtension)") && !isHidden(subpath: p) {
      try action(directory.appendingPathComponent(p))
    }
  }

  /// Returns `true` iff a component of `p`, a relative path, names a hidden file or directory,
  /// such as an editor's lock file (`.#main.hylo`) or a resource fork (`._main.hylo`).
  private static func isHidden(subpath p: String) -> Bool {
    p.split(whereSeparator: { ($0 == "/") || ($0 == "\\") }).contains(where: { $0.first == "." })
  }

  /// Calls `action` on each source file in `directory` having the extension `pathExtension`.
  public static func forEach(
    in directory: URL, withPathExtension pathExtension: String = "hylo",
    _ action: (SourceFile) throws -> Void
  ) throws {
    try forEachURL(in: directory, { (u) in try action(SourceFile(contentsOf: u)) })
  }

}

extension SourceFile: RandomAccessCollection {

  public typealias Element = Character

  public typealias Index = String.Index

  public var startIndex: Index { text.startIndex }

  public var endIndex: Index { text.endIndex }

  public func index(after i: Index) -> Index { text.index(after: i) }

  public func index(before i: Index) -> Index { text.index(before: i) }

  public subscript(i: Index) -> Element { text[i] }

}

extension SourceFile: ExpressibleByStringLiteral {

  /// Creates a virtual source file with the given contents.
  public init(stringLiteral contents: String) {
    self.init(contents: contents)
  }

}

extension SourceFile: Archivable {

  public init<A>(from archive: inout ReadableArchive<A>, in context: inout Any) throws {
    let n = try archive.read(FileName.self)
    let s = try archive.read(String.self)
    self.init(name: n, contents: s)
  }

  public func write<A>(to archive: inout WriteableArchive<A>, in context: inout Any) throws {
    try archive.write(name)
    try archive.write(text)
  }

}

/// A 0-based line index and 0-based UTF-16 column offset in that line.
@Archivable
public struct LineAndUTF16Offset: Hashable, Sendable {

  /// Internal representation of `self`.
  private let _line: UInt32

  /// The 0-based offset in the line.
  private let _offset: UInt32

  /// Creates an instance with the given properties.
  fileprivate init(line: Int, offset: Int) {
    self._line = UInt32(line)
    self._offset = UInt32(offset)
  }

  /// Internal representation of `self`.
  public var line: Int { Int(_line) }

  /// The 0-based offset in the line.
  public var offset: Int { Int(_offset) }

}
