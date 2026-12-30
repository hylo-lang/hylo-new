import Archivist

/// An expression capable of evaluating calls to unsafe functions.
@Archivable
public struct UnsafeExpression: Expression {

  /// The unsafe marker of the expression.
  public let marker: Token

  /// The expression being marked.
  public let value: ExpressionIdentity

  /// The site from which `self` was parsed.
  public let site: SourceSpan

  /// Creates an instance with the given properties.
  public init(marker: Token, value: ExpressionIdentity, site: SourceSpan) {
    self.marker = marker
    self.value = value
    self.site = site
  }

}

extension UnsafeExpression: Showable {

  /// Returns a textual representation of `self` using `printer`.
  public func show(using printer: inout TreePrinter) -> String {
    "unsafe \(printer.show(value))"
  }

}
