/// The way a sub-expression is used by its enclosing expression.
///
/// Instances of this type describe the context in which an expression is used, which may contain
/// information relevant to infer its type.
internal struct SyntaxUsage: Equatable {

  /// The syntactic role a of an expression.
  internal enum Role: Equatable {

    /// The expression is used in an unspecified way.
    case unspecified

    /// The expression denotes a type ascription.
    case ascription

    /// The expression denotes as the callee of a function call.
    case function(labels: [String?])

    /// The expression denotes as the callee of a subscript call.
    case `subscript`(labels: [String?])

  }

  /// The role of the expression.
  internal let role: Role

  /// The expected type of the expression, if any.
  internal let expectedType: AnyTypeIdentity?

  /// Creates an instance with the given properties.
  internal init(_ role: Role, expecting expectedType: AnyTypeIdentity? = nil) {
    self.role = role
    self.expectedType = expectedType
  }

  /// Creates an instance denoting the useage of a callee applied with given `style` and `labels`,
  /// and returning or projecting an instance of `expectedType`.
  internal init(_ style: Call.Style, labels: [String?], output: AnyTypeIdentity? = nil) {
    switch style {
    case .parenthesized:
      self.init(.function(labels: labels), expecting: output)
    case .bracketed:
      self.init(.subscript(labels: labels), expecting: output)
    }
  }

  /// An unspecified usage.
  static let unspecified = SyntaxUsage(.unspecified, expecting: nil)

}
