import Archivist
import Utilities

/// The type of a tuple.
@Archivable
public struct Tuple: TypeTree {

  /// The internal representation of a tuple type.
  @Archivable
  public enum Representation: Hashable, Sendable {

    /// An heterogeneous composition.
    case product([AnyTypeIdentity])

    /// A homogeneous composition.
    case buffer(element: AnyTypeIdentity, count: Int)

  }

  /// The internal representation of this type.
  public let representation: Representation

  /// Creates an empty tuple.
  public init() {
    self.representation = .product([])
  }

  /// Creates a tuple with the given elements.
  public init<S: Sequence>(_ elements: S) where S.Element: TypeIdentity {
    var allSame = true
    var members: [AnyTypeIdentity] = .init(minimumCapacity: elements.underestimatedCount)
    for e in elements {
      members.append(e.erased)
      allSame = allSame && (members.first == members.last)
    }

    if members.isEmpty || !allSame {
      self.representation = .product(members)
    } else {
      self.representation = .buffer(element: members[0], count: members.count)
    }
  }

  /// Creates a buffer with the given properties.
  ///
  /// - Requires: `n` is greater than or equal to zero.
  public init<T: TypeIdentity>(repeating e: T, count n: Int) {
    precondition(n >= 0)
    self.representation = (n > 0) ? .buffer(element: e.erased, count: n) : .product([])
  }

  /// Properties about `self`.
  public var properties: TypeProperties {
    switch representation {
    case .product(let ms):
      return ms.reduce(TypeProperties(), { (a, i) in a.union(i.properties) })
    case .buffer(let e, _):
      return e.properties
    }
  }

  /// Returns `self`, which is in `store`, with its parts transformed by `transform(_:_:)`.
  public func modified(
    in store: inout TypeStore,
    by transform: (inout TypeStore, AnyTypeIdentity) -> TypeTransformAction
  ) -> Tuple {
    switch representation {
    case .product(let ms):
      return .init(ms.map({ (a) in store.map(a, transform) }))
    case .buffer(let e, let n):
      return .init(repeating: store.map(e, transform), count: n)
    }
  }

}

extension Tuple: Collection {

  public typealias Index = Int

  public typealias Element = AnyTypeIdentity

  public var startIndex: Int {
    0
  }

  public var endIndex: Int {
    switch representation {
    case .product(let ms):
      return ms.count
    case .buffer(_, let n):
      return n
    }
  }

  public func index(after i: Int) -> Int {
    i + 1
  }

  public subscript(i: Int) -> AnyTypeIdentity {
    switch representation {
    case .product(let ms):
      return ms[i]
    case .buffer(let e, let n):
      precondition(i < n, "index is out of bounds")
      return e
    }
  }

}

extension Tuple: Showable {

  /// Returns a textual representation of `self` using `printer`.
  public func show(using printer: inout TreePrinter) -> String {
    switch representation {
    case .product(let ms) where ms.isEmpty:
      return "Void"
    case .product(let ms):
      return "{\(printer.show(ms))}"
    case .buffer(let e, let n):
      return "\(printer.show(e))[\(n)]"
    }
  }

}
