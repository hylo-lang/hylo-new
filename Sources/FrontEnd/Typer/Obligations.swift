import OrderedCollections

/// A set of formulae to be proven for checking the type of a syntax tree.
internal struct Obligations {

  /// A set of constraints to solve.
  internal private(set) var constraints: [any Constraint]

  /// A table from syntax tree to its inferred type.
  internal private(set) var typeAssignments: Solution.TypeAssignments

  /// A table from name component to its declaration.
  internal private(set) var nameBindings: Solution.NameBindings

  /// A set of callbacks to be applied once this set of obligations has been discharged.
  internal private(set) var callbacks: [(inout Typer) -> Void]

  /// `true` iff a this set cannot be discharged because.
  internal private(set) var isUnsatisfiable: Bool

  /// Creates an empty set.
  internal init() {
    self.constraints = []
    self.typeAssignments = [:]
    self.nameBindings = [:]
    self.callbacks = []
    self.isUnsatisfiable = false
  }

  /// Creates a set from a finite sequence of constraints.
  internal init<S: Sequence<any Constraint>>(_ constraints: S) {
    self.init()
    for c in constraints { assume(c) }
  }

  /// Marks `self` to be unsatisfiable.
  internal mutating func setUnsatisfiable() {
    isUnsatisfiable = true
  }

  /// Assumes that `k` holds.
  internal mutating func assume<T: Constraint>(_ k: T) {
    if !k.isTrivial { constraints.append(k) }
  }

  /// Assumes that `n` refers to `r`.
  internal mutating func assume(_ n: OverloadConstraint.Subject, boundTo r: DeclarationReference) {
    nameBindings[n] = r
  }

  /// Assumes that `n` `n` has type `t` and returns `t`.
  @discardableResult
  internal mutating func assume<T: SyntaxIdentity>(
    _ n: T, hasType t: AnyTypeIdentity, at site: SourceSpan
  ) -> AnyTypeIdentity {
    if let u = typeAssignments[n.erased] {
      assume(EqualityConstraint(lhs: t, rhs: u, site: site))
    } else {
      typeAssignments[.init(n)] = t
    }

    if t[.hasError] { setUnsatisfiable() }
    return t
  }

  /// Registers `callback` to be applied after this set of obligations has been discharged.
  internal mutating func finally(_ callback: @escaping (inout Typer) -> Void) {
    callbacks.append(callback)
  }

}
