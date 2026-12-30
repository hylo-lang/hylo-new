/// An IR value together with its type.
///
/// This struct serves as a helper to bundle related arguments. Let `s` be an instance and `f` a
/// function in which `v` is defined, then `f.result(of: s.value).type == s.type`.
internal struct TypedIRValue<T: TypeIdentity> {

  /// The value.
  internal let value: IRValue

  /// The type of which `value` is an instance.
  internal let type: T

  /// Creates an instance with the given properties.
  ///
  /// - Requires: `t` is dealiased.
  internal init(_ v: IRValue, instanceOf t: T) {
    assert(!t.erased[.hasAliases])
    self.value = v
    self.type = t
  }

}
