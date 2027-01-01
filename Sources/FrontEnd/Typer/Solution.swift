import OrderedCollections

/// The solution of a type constraint system.
internal struct Solution {

  /// A table from syntax tree to its inferred type.
  internal typealias TypeAssignments = OrderedDictionary<AnySyntaxIdentity, AnyTypeIdentity>

  /// A table from name component to its declaration.
  internal typealias NameBindings = OrderedDictionary<
    OverloadConstraint.Subject, DeclarationReference
  >

  /// A table from expression to its elaboration.
  internal typealias Elaborations = [(ExpressionIdentity, WitnessExpression)]

  /// The type and term substitutions made by the solver.
  internal let substitutions: SubstitutionTable

  /// The types inferred by the solver for each tree related to this solution.
  internal let typeAssignments: TypeAssignments

  /// The name binding assumptions made by the solver.
  internal let nameBindings: NameBindings

  /// The elaborations made by the solver.
  internal let elaborations: Elaborations

  /// The argument elaborations made by the solver.
  internal let argumentElaborations: [(Call.ID, ParameterBindings)]

  /// The diagnostics associated with the solution.
  internal private(set) var diagnostics: DiagnosticSet

  /// The number of penalties associated with the solution.
  internal let penalties: Int

  /// Creates an instance with the given properties.
  internal init(
    substitutions: SubstitutionTable = .init(),
    typeAssignments: OrderedDictionary<AnySyntaxIdentity, AnyTypeIdentity> = .init(),
    nameBindings: NameBindings = .init(),
    elaborations: [(ExpressionIdentity, WitnessExpression)] = .init(),
    argumentElaborations: [(Call.ID, ParameterBindings)] = .init(),
    diagnostics: DiagnosticSet = .init(),
    penalties: Int = 0
  ) {
    self.substitutions = substitutions
    self.typeAssignments = typeAssignments
    self.nameBindings = nameBindings
    self.elaborations = elaborations
    self.argumentElaborations = argumentElaborations
    self.diagnostics = diagnostics
    self.penalties = penalties
  }

  /// Adds `d` to the solution's diagnostics.
  internal mutating func add(_ d: Diagnostic) {
    diagnostics.insert(d)
  }

  /// A measure of the fitness of this solution.
  internal var score: SolutionScore {
    .init(errors: diagnostics.elements.count, penalties: penalties)
  }

}
