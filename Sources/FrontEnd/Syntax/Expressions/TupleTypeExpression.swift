import Archivist

/// The expression of a tuple type.
@Archivable
public struct TupleTypeExpression: Expression {

  /// The types of the elements.
  public let elements: [ExpressionIdentity]

  /// The site from which `self` was parsed.
  public let site: SourceSpan

  /// Creates an instance with the given properties.
  public init(elements: [ExpressionIdentity], site: SourceSpan) {
    self.elements = elements
    self.site = site
  }

}

extension TupleTypeExpression: Showable {

  /// Returns a textual representation of `self` using `printer`.
  public func show(using printer: inout TreePrinter) -> String {
    "{\(printer.show(elements))}"
  }

}
