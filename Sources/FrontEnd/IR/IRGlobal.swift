import Archivist

/// A global variable in Hylo IR.
@Archivable
public struct IRGlobal: Hashable, Sendable {

  /// The name of an global IR variable.
  @Archivable
  public enum Name: Hashable, Sendable {

    /// The identity of a variable lowered from sources.
    case lowered(BindingDeclaration.ID)

    /// The identity of a type witness.
    ///
    /// This case is for naming global constants representing type witnesses. The payload is the
    /// type whose properties are witnessed. Note that this type is different from the type of the
    /// global constant itself.
    ///
    /// - Requires: The payload is dealiased.
    case witness(AnyTypeIdentity)

  }

  /// The name of the variable.
  public let name: Name

  /// The type of the allocated storage.
  public let storageType: AnyTypeIdentity

  /// The alignment of the allocated storage.
  public let alignment: IRAlignment

  /// The function defining the value initializing the storage, if any.
  ///
  /// This property is `nil` if `name` identifies a type witness. In that case, the value of the
  /// global is defined by its name (i.e., the associated value of the `.witness` case).
  public let initializer: IRFunction.Name?

  /// Creates an instance with the given properties.
  public init(
    name: Name, storageType: AnyTypeIdentity, alignment: IRAlignment, initializer: IRFunction.Name?
  ) {
    self.name = name
    self.storageType = storageType
    self.alignment = alignment
    self.initializer = initializer
  }

}

extension IRGlobal: Showable {

  /// Returns a textual representation of `self` using `printer`.
  public func show(using printer: inout TreePrinter) -> String {
    "global \(printer.show(name)) as \(printer.show(storageType)), \(printer.show(alignment))"
  }

}

extension IRGlobal.Name: Showable {

  /// Returns a textual representation of `self` using `printer`.
  public func show(using printer: inout TreePrinter) -> String {
    switch self {
    case .lowered(let d):
      return printer.program.debugName(of: .init(d))
    case .witness(let t):
      return "#witness(\(printer.show(t)))"
    }
  }

}
