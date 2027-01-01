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

    /// The expression denotes an argument.
    case argument

    /// The expression denotes the qualification of an identifier.
    case qualification

    /// The expression denotes a callee.
    case callee(Call.Style, labels: [String?])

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

  /// An unspecified usage.
  static let unspecified = SyntaxUsage(.unspecified, expecting: nil)

}
