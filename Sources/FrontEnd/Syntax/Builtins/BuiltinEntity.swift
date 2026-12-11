import Archivist

/// An entity built in the compiler.
///
/// Such entities may be referred to from source (e.g. `Builtin` in `Builtin.add_i8(_:_:)`) but are
/// not declared in the standard library or elsewhere.
@Archivable
public enum BuiltinEntity: Hashable, Sendable {

  /// The `Self` alias.
  case selfAlias

  /// The `Metatype` alias.
  case metatypeAlias

  /// The `Never` alias.
  case neverAlias

  /// The `Void` alias.
  case voidAlias

  /// The built-in module.
  case module

  /// The witness of a coercion.
  case coercion

  /// The witness of a tuple's structural conformance.
  case tupleConformance

  /// A built-in type.
  case type

  /// A built-in function.
  case function(BuiltinFunction)

}
