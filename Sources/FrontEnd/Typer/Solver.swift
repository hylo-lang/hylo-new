import Algorithms
import OrderedCollections
import Utilities

/// The constraint solving algorithm of Hylo's type system.
internal struct Solver {

  /// A typer for querying type relations and resolve names.
  private var typer: Typer! = nil

  /// The score of the best known solution so far.
  private var best: SolutionScore = .worst

  /// The score of the partial solution computed so far.
  private var current: SolutionScore = .zero

  /// The constraints to satisfy.
  private var goals: [any Constraint] = []

  /// A map from goal its outcome.
  private var outcomes: [GoalOutcome] = []

  /// The set of fresh goals.
  private var fresh: [GoalIdentity] = []

  /// The set of goals that can't be solved yet due to missing type assumptions.
  private var stale: [GoalIdentity] = []

  /// The number of root goals.
  private let rootCount: Int

  /// A table from syntax tree to its inferred type.
  private let typeAssignments: Solution.TypeAssignments

  /// The type and term substitutions made by the solver.
  ///
  /// This map is monotonically extended during constraint solving to assign a type or term to each
  /// open variable in the constraint system. A system is complete if it can be used to derive a
  /// complete substitution map w.r.t. its open variables.
  private var substitutions = SubstitutionTable()

  /// The name binding assumptions made by the solver.
  ///
  /// This map is monotonically extended during constraint solving to assign a declaration to each
  /// unresolved name expression in the constraint system. A system is complete if it can be used
  /// to derive a complete name binding map w.r.t. its unresolved name expressions.
  private var nameBindings: Solution.NameBindings

  /// The elaborations made by the solver.
  ///
  /// This map is monotonically extended when inference determines that an expression should be
  /// coerced or desugared.
  private var elaborations: [(ExpressionIdentity, WitnessExpression)] = []

  /// The argument elaborations made by the solver.
  ///
  /// This map is monotonically extended for each call constraint that the solver discharges.
  private var argumentElaborations: [(Call.ID, ParameterBindings)] = []

  /// The current indentation level for logging message, or `-1` if logging is disabled.
  private var indentation: Int

  /// Creates an instance for discharging `obligations`, logging a trace of inference steps iff
  /// `loggingIsEnabled` is `true`.
  internal init(_ obligations: Obligations, withLoggingEnabled loggingIsEnabled: Bool) {
    self.rootCount = obligations.constraints.count
    self.typeAssignments = obligations.typeAssignments
    self.nameBindings = obligations.nameBindings
    self.indentation = loggingIsEnabled ? 0 : -1
    insert(fresh: obligations.constraints)
  }

  /// Returns a copy of `base` with its `typer` set to `nil`.
  private init(forking base: Self) {
    self = base
    self.typer = nil
  }

  /// The program containing the module being typed.
  internal var program: Program {
    get { typer.program }
    _modify { yield &typer.program }
  }

  /// Returns a solution discharging the goals in `self` using `typer` for querying type relations
  /// and resolve names.
  internal mutating func solution(using typer: inout Typer) -> Solution {
    log("steps:")
    return solution(betterThanOrEqualTo: .worst, using: &typer)!
  }

  /// Returns a solution discharging the goals in `self` with a score better than or equal to
  /// `best` using `typer` for querying type relations and resolve names.
  ///
  /// A goal is discharged either by concluding that it is implied by the assumptions made in the
  /// solution under construction, or by adding new assumptions to this solution. This logic is
  /// implemented by the `solve(xxx:)` methods. Each of these methods succeeds if it can satisfy
  /// the goal, fails if it can show that the goal is unsatisfiable, or postpones the discharge if
  /// the solution under construction does not provide enough information to conclude either way.
  ///
  /// Every time a goal is processed, it is first updated with all the assumption already made in
  /// the solution being constructed and the types that it constrains are dealiased. For instance,
  /// if `A` is an alias for `Int`, then an equality constraint `%0 =:= A` processed in a solution
  /// that has already assigned `%0` to `Int` is discharged as though it was spelled `Int =:= Int`.
  private mutating func solution(
    betterThanOrEqualTo best: SolutionScore, using typer: inout Typer
  ) -> Solution? {
    self.typer = consume typer
    defer { typer = self.typer.sink() }

    while let g = fresh.popLast() {
      goals[g].update { (t) in
        let u = self.typer.program.types.reify(t, applying: substitutions, withVariables: .kept)
        return self.typer.program.types.dealiased(u)
      }
      log("- solve: " + self.typer.program.show(goals[g]))

      let status = indenting { (me) -> SolverStatus in
        assert(me.outcomes[g].isPending, "goal already discharged")

        let o: GoalOutcome
        switch me.goals[g] {
        case is EqualityConstraint:
          o = me.solve(equality: g)
        case is CoercionConstraint:
          o = me.solve(coercion: g)
        case is WideningConstraint:
          o = me.solve(widening: g)
        case is ConstructorConversionConstraint:
          o = me.solve(constructorConversion: g)
        case is CallConstraint:
          o = me.solve(call: g)
        case is StaticCallConstraint:
          o = me.solve(staticCall: g)
        case is MemberConstraint:
          o = me.solve(member: g)
        case is TupleMemberConstraint:
          o = me.solve(tupleMember: g)
        case is DisjunctionConstraint:
          return me.solve(disjunction: g).map(SolverStatus.terminated(_:)) ?? .canceled
        case is OverloadConstraint:
          return me.solve(overload: g).map(SolverStatus.terminated(_:)) ?? .canceled
        default:
          unreachable()
        }

        me.log(outcome: o)
        me.outcomes[g] = o
        if me.outcomes.failed(g) { me.current.errors += 1 }

        return me.current > best ? .canceled : .running
      }

      switch status {
      case .running:
        if fresh.isEmpty { refreshCoercionAndWideningConstraints() }
      case .canceled:
        return nil
      case .terminated(let result):
        return result
      }
    }

    // Not enough context to solve the remaining stale constraints.
    while let g = stale.popLast() {
      outcomes[g] = .failure { (_, _, _, _) in
        ()  // TODO: Diagnose stale constraints
      }
    }

    assert(goals.indices.allSatisfy({ (g) in !outcomes[g].isPending }))
    return formSolution()
  }

  /// Discharges `g`, which is an equality constraint.
  private mutating func solve(equality g: GoalIdentity) -> GoalOutcome {
    let k = goals[g] as! EqualityConstraint

    if let s = program.types.unifiable(k.lhs, k.rhs) {
      for (t, u) in s.assignments { assume(t, equals: u) }
      return .success
    } else {
      return .failure { (ss, _, tp, ds) in
        let t = tp.program.types.reify(k.lhs, applying: ss)
        let u = tp.program.types.reify(k.rhs, applying: ss)
        let m = tp.program.format("type '%T' is not compatible with '%T'", [t, u])
        ds.insert(.init(.error, m, at: k.site))
      }
    }
  }

  /// Discharges `g`, which is a coercion constraint.
  private mutating func solve(coercion g: GoalIdentity) -> GoalOutcome {
    let k = goals[g] as! CoercionConstraint

    if k.isTrivial {
      return .success
    } else if k.lhs.isVariable || (k.rhs.isVariable && program.types.hasContext(k.lhs)) {
      return postpone(g)
    }

    // Summon a coercion.
    let es = typer.coerced(k.origin, withType: k.lhs, toMatch: k.rhs)

    // Coercion succeeded?
    if let pick = es.uniqueElement {
      for (t, u) in pick.substitutions.assignments { assume(t, equals: u) }
      if pick.witness.value != .identity(k.origin) {
        let w = program.types.reify(
          pick.witness, applying: pick.substitutions, withVariables: .kept)
        elaborations.append((k.origin, w))
      }
      return .success
    }

    // Coercion failed but it may succeed with more context?
    else if k.rhs[.hasVariable] {
      return postpone(g)
    }

    // Coercion failed.
    else { return .failure(diagnoseInvalidCoercion(k)) }
  }

  /// Returns the simplification of `k` as an equality between its operands.
  private mutating func simplify(_ k: CoercionConstraint) -> GoalOutcome {
    if k.rhs.isVariable && program.types.hasContext(k.lhs) {
      return .failure(diagnoseInvalidCoercion(k))
    } else {
      let e = EqualityConstraint(lhs: k.lhs, rhs: k.rhs, site: k.site)
      let s = schedule(e)
      return .forward([s], diagnoseInvalidCoercion(k))
    }
  }

  /// Returns a function diagnosing a failure to solve a `k` due to an invalid coercion.
  private func diagnoseInvalidCoercion(_ k: CoercionConstraint) -> DiagnoseFailure {
    { (ss, _, tp, ds) in
      let t = tp.program.types.reify(k.lhs, applying: ss)
      let u = tp.program.types.reify(k.rhs, applying: ss)

      switch k.reason {
      case .argument:
        ds.insert(tp.program.cannotPass(argument: t, to: u, at: k.site))

      case .ascription:
        ds.insert(tp.program.doesNotDenoteType(k.origin))

      case .statement where tp.program.types.dealiased(u) == .void:
        ds.insert(tp.program.unusedValue(k.origin, instanceOf: t, level: .error))

      default:
        let scopeOfUse = tp.program.parent(containing: k.origin)
        let (usings, lhs) = tp.program.types.open(t)
        var notes: [Diagnostic] = []

        if let s = tp.program.types.unifiable(lhs, u) {
          for using in usings {
            let x = tp.program.types.reify(using, applying: s)
            if x[.hasError] { continue }

            let ws = tp.summon(x, in: scopeOfUse)
            if ws.count != 1 {
              notes.append(
                tp.program.noUniqueGivenInstance(of: x, found: ws, at: k.site).as(.note))
            }
          }
        }

        ds.insert(tp.program.noCoercion(from: t, to: u, at: k.site, because: notes))
      }
    }
  }

  /// Discharges `g`, which is a widening constraint.
  private mutating func solve(widening g: GoalIdentity) -> GoalOutcome {
    let k = goals[g] as! WideningConstraint

    // Check that the left-hand side can be widened to the right-hand side.
    switch program.types.tag(of: k.rhs) {
    case TypeVariable.self:
      return postpone(g)

    default:
      return simplify(k)
    }
  }

  /// Returns the simplification of `k` as an equality between its operands.
  private mutating func simplify(_ k: WideningConstraint) -> GoalOutcome {
    let e = EqualityConstraint(lhs: k.lhs, rhs: k.rhs, site: k.site)
    let s = schedule(e)
    return .forward([s]) { (ss, _, tp, ds) in
      let t = tp.program.types.reify(e.lhs, applying: ss)
      let u = tp.program.types.reify(e.rhs, applying: ss)
      ds.insert(tp.program.noConversion(from: t, to: u, at: e.site))
    }
  }

  /// Discharges `g`, which is a constructor conversion constraint.
  private mutating func solve(constructorConversion g: GoalIdentity) -> GoalOutcome {
    let k = goals[g] as! ConstructorConversionConstraint

    // Can't do anything before we've inferred the type of the source.
    if k.lhs.isVariable {
      return postpone(g)
    }

    // Is the source an initializer?
    else if let t = program.types.asConstructor(k.lhs) {
      let subgoal = schedule(EqualityConstraint(lhs: k.rhs, rhs: t, site: k.site))
      return delegate([subgoal])
    }

    // The source isn't an initializer.
    else {
      return .failure { (ss, _, tp, ds) in
        let t = tp.program.types.reify(k.lhs, applying: ss)
        let m = tp.program.format("cannot use value of type '%T' as a constructor", [t])
        ds.insert(.init(.error, m, at: k.site))
      }
    }
  }

  /// Discharges `g`, which is a call constraint.
  private mutating func solve(call g: GoalIdentity) -> GoalOutcome {
    let k = goals[g] as! CallConstraint

    // Can't do anything before we've inferred the type of the callee.
    let (context, head) = program.types.contextAndHead(k.callee)
    if head.isVariable {
      return postpone(g)
    }

    // Callee doesn't have the right shape?
    if let w = program.types.seenAsTermAbstraction(head) {
      if program.types[w].style != program[k.origin].style { return invalidCallee(k) }
    } else {
      return solve(sugaredCall: g, memberOf: head)
    }

    var subgoals: [GoalIdentity] = []
    let coercion: GoalIdentity
    let callee: AnyTypeIdentity

    // Are there context parameters to elaborate?
    if context.isEmpty {
      coercion = -1
      callee = head
    } else {
      let f = program[k.origin].callee
      (_, callee) = program.types.open(k.callee)
      coercion = schedule(
        CoercionConstraint(on: f, from: k.callee, to: callee, at: program[f].site))
      subgoals.append(coercion)
    }

    // Argument list has the right shape?
    let w = program.types.seenAsTermAbstraction(callee)!
    guard let (bs, ss, inplace) = matches(k, w) else {
      let expected = program.types[w].labels
      return .failure { (_, _, tp, ds) in
        let ls = tp.program[k.origin].labels
        ds.insert(tp.program.incompatibleLabels(found: ls, expected: expected, at: k.site))
      }
    }

    // Infer the output type.
    let m = inplace || program.isMarkedForMutation(program[k.origin].callee)
    if let o = program.types.resultOfApplying(callee, mutably: m) {
      subgoals.append(schedule(EqualityConstraint(lhs: o, rhs: k.output, site: k.site)))
    } else {
      assert(program.types.tag(of: callee) == Bundle.self)
      return .failure { (ss, _, tp, ds) in
        let t = tp.program.types.reify(callee, applying: ss)
        let e = tp.program.cannotCall(t, mutably: m, at: tp.program[k.origin].site)
        ds.insert(e)
      }
    }

    if bs.hasDefaulted {
      argumentElaborations.append((k.origin, bs))
    }

    for s in ss {
      subgoals.append(schedule(s))
    }

    return .forward(subgoals) { (substitutions, outcomes, typer, ds) in
      // Diagnose failures to coerce callees first.
      if coercion >= 0, let f = outcomes.diagnosticBuilder(coercion) {
        f(substitutions, outcomes, &typer, &ds)
      } else {
        outcomes.diagnoseFailures(in: subgoals, into: &ds, using: substitutions, &typer)
      }
    }
  }

  /// Discharges `g`, which is a call constraint for an expression in which the callee may be a
  /// sugared reference to a call operator.
  ///
  /// The callee under constraint is an instance of `qualification`, which is not an arrow type.
  /// The goal is discharged by resolving a member `postfix()` or `postfix[]` depending on the
  /// syntax of the call. If no candidate is found, the failure is diagnosed as an invalid use of
  /// `qualification`. Otherwise, the solver continues as though the member's name had been spelled
  /// explicitly. In this case, the binding assumptions are extended so that the callee can be
  /// properly elaborated later (see `Typer.commit(_to:)`).
  private mutating func solve(
    sugaredCall g: GoalIdentity, memberOf qualification: AnyTypeIdentity
  ) -> GoalOutcome {
    let k = goals[g] as! CallConstraint
    assert(!qualification.isVariable)

    let n = Name(program[k.origin].style)
    let s = program.parent(containing: k.origin)
    let candidates = typer.resolve(n, memberOf: qualification, visibleFrom: s)
    if candidates.isEmpty {
      return invalidCallee(k)
    }

    var o = Obligations()
    let r = SyntaxUsage.Role.callee(program[k.origin].style, labels: program[k.origin].labels)
    let u = SyntaxUsage(r, expecting: k.output)
    let m = OverloadConstraint.Subject.elidedCallOperator(call: k.origin)

    switch typer.assume(m, boundTo: candidates, for: u, at: k.site, in: &o) {
    case .left(let t):
      nameBindings.merge(o.nameBindings, uniquingKeysWith: { (_, _) in unreachable() })
      let elaborated = CallConstraint(
        callee: t, arguments: k.arguments, output: k.output, origin: k.origin, site: k.site)
      var subgoals = [schedule(elaborated)]
      subgoals.append(contentsOf: o.constraints.map({ (c) in schedule(c) }))
      return delegate(subgoals)

    case .right(let e):
      return .failure { (_, _, _, d) in d.insert(e) }
    }
  }

  /// Returns how the types of the arguments in `k` match the parameters of `f`.
  ///
  /// If the arguments in `k` match, this method returns a triple `(bs, ss, inplace)` where `bs`
  /// maps each parameter of `f` to its value, `ss` contains coercion constraints resulting from
  /// argument passing, and `inplace` is `true` iff at least one of the arguments passed to an
  /// `auto` parameter is  marked for mutation.
  ///
  /// If the arguments in `k` do not match, this method returns `nil`.
  private mutating func matches(
    _ k: CallConstraint, _ f: Arrow.ID
  ) -> (bingings: ParameterBindings, subgoals: [CoercionConstraint], inplace: Bool)? {
    var bindings = ParameterBindings()
    var subgoals: [CoercionConstraint] = []

    var inplace = false
    var i = 0
    for p in program.types[f].inputs {
      // Is there's an explicit argument with the right label?
      if (k.arguments.count > i) && (k.arguments[i].label == p.label) {
        let v = program[k.origin].arguments[i].value
        let a = k.arguments[i]
        bindings.append(.explicit(i))
        subgoals.append(
          CoercionConstraint(
            on: v, from: a.type, to: p.type, reason: .argument, at: program[v].site))
        i += 1

        // Is the argument mutating an `auto` parameter?
        if (p.access == .auto) && program.isMarkedForMutation(v) { inplace = true }
      }

      // The parameter has a default value?
      else if let e = p.defaultValue {
        bindings.append(.defaulted(e))
        continue
      }

      // Arguments do not match.
      else { return nil }
    }

    assert(bindings.elements.count == program.types[f].inputs.count)
    return i == k.arguments.count ? (bindings, subgoals, inplace) : nil
  }

  /// Returns a failure to solve a `k` due to an invalid callee type.
  private func invalidCallee(_ k: CallConstraint) -> GoalOutcome {
    .failure { (ss, _, tp, ds) in
      let t = tp.program.types.reify(k.callee, applying: ss)
      let e = tp.program.cannotCall(
        tp.program[k.origin].callee, typed: t, tp.program[k.origin].style)
      ds.insert(e)
    }
  }

  /// Discharges `g`, which is a static call constraint.
  private mutating func solve(staticCall g: GoalIdentity) -> GoalOutcome {
    let k = goals[g] as! StaticCallConstraint
    assert(k.arguments.count == program[k.origin].arguments.count)

    // Can't do anything before we've inferred the type of the callee.
    if k.callee.isVariable {
      return postpone(g)
    }

    // Is the callee a universal type?
    if let u = program.types[k.callee] as? UniversalType {
      if u.parameters.count != k.arguments.count {
        return invalidArgumentCount(k, expected: u.parameters.count)
      }

      let ss = TypeArguments(mapping: u.parameters, to: k.arguments)
      let t = program.types.substitute(ss, in: u.head)
      let subgoal = schedule(EqualityConstraint(lhs: k.output, rhs: t, site: k.site))
      return delegate([subgoal])
    }

    // Is the callee a higher-kinded type parameter?
    if let u = program.types.cast(k.callee, to: GenericParameter.self) {
      let parameters = program.types.parameters(of: u)
      if parameters.count != k.arguments.count {
        return invalidArgumentCount(k, expected: parameters.count)
      }

      let ss = TypeArguments(mapping: parameters, to: k.arguments)
      let t = program.types.demand(TypeApplication(abstraction: u.erased, arguments: ss)).erased
      let subgoal = schedule(EqualityConstraint(lhs: k.output, rhs: t, site: k.site))
      return delegate([subgoal])
    }

    // The callee is not application.
    return invalidArgumentCount(k, expected: 0)
  }

  /// Returns a failure to solve a `k` due to an invalid number of arguments.
  private func invalidArgumentCount(
    _ k: StaticCallConstraint, expected: Int
  ) -> GoalOutcome {
    .failure { (ss, _, tp, ds) in
      let f = if let n = tp.program.cast(tp.program[k.origin].callee, to: NameExpression.self) {
        "'\(tp.program[n].name)'"
      } else {
        tp.program.format("value of type '%T'", [tp.program.types.reify(k.callee, applying: ss)])
      }

      let m = if expected == 0 {
        "\(f) takes no compile-time arguments"
      } else {
        "\(f) takes \(expected) compile-time argument(s); found \(k.arguments.count)"
      }

      ds.insert(
        .init(.error, m, at: tp.program.spanForDiagnostic(about: tp.program[k.origin].callee)))
    }
  }

  /// Discharges `g`, which is a member constraint.
  private mutating func solve(member g: GoalIdentity) -> GoalOutcome {
    let k = goals[g] as! MemberConstraint

    // Can't do anything before we've inferred the type of the qualification.
    if k.qualification.isVariable || program.types.isMetatype(k.qualification, of: \.isVariable) {
      return postpone(g)
    }

    var o = Obligations()
    let n = program[k.member].name
    let s = program.parent(containing: k.member)
    let candidates = typer.resolve(n.value, memberOf: k.qualification, visibleFrom: s)
    if candidates.isEmpty {
      return .failure { (ss, _, tp, ds) in
        let t = tp.program.types.reify(k.qualification, applying: ss)
        ds.insert(tp.program.undefinedSymbol(tp.program[k.member].name, memberOf: t))
      }
    }

    switch typer.assume(.name(k.member), boundTo: candidates, for: k.usage, at: k.site, in: &o) {
    case .left(let t):
      nameBindings.merge(o.nameBindings, uniquingKeysWith: { (_, _) in unreachable() })
      var subgoals = [schedule(EqualityConstraint(lhs: t, rhs: k.type, site: k.site))]
      subgoals.append(contentsOf: o.constraints.map({ (c) in schedule(c) }))
      return delegate(subgoals)

    case .right(let e):
      return .failure { (_, _, _, d) in d.insert(e) }
    }
  }

  /// Discharges `g`, which is a member constraint.
  private mutating func solve(tupleMember g: GoalIdentity) -> GoalOutcome {
    let k = goals[g] as! TupleMemberConstraint

    // Can't do anything before we've inferred the type of the container.
    if k.parent.isVariable || program.types.isMetatype(k.parent, of: \.isVariable) {
      return postpone(g)
    }

    // Is the parent container a tuple?
    else if let p = program.types.cast(k.parent, to: Tuple.self) {
      let i = k.member.value
      if i < program.types[p].count {
        let e = EqualityConstraint(lhs: program.types[p][i], rhs: k.type, site: k.site)
        let s = schedule(e)
        return delegate([s])
      }
    }

    // Otherwise we're out of luck.
    return invalidTupleMember(k)
  }

  /// Returns a failure to solve `k` due to an invalid member selection.
  private func invalidTupleMember(_ k: TupleMemberConstraint) -> GoalOutcome {
    .failure { (ss, _, tp, ds) in
      let t = tp.program.types.reify(k.parent, applying: ss)
      let n = Parsed(Name(identifier: "\(k.member.value)"), at: k.member.site)
      ds.insert(tp.program.undefinedSymbol(n, memberOf: t))
    }
  }

  /// Discharges `g`, which is a disjunction.
  private mutating func solve(disjunction g: GoalIdentity) -> Solution? {
    let k = goals[g] as! DisjunctionConstraint

    var explorations: [ExplorationResult<AnyTypeIdentity>] = []
    for (i, choice) in k.candidates.uniqued().enumerated() {
      let equality = EqualityConstraint(lhs: k.subject, rhs: choice, site: k.site)
      log("- pick: \(program.show(equality))")

      explore(choice: choice, updating: &explorations) { [best] (fork, typer, rhs) in
        fork.current.penalties += i
        let subgoal = fork.insert(fresh: equality)
        fork.outcomes[g] = fork.delegate([subgoal])
        return fork.solution(betterThanOrEqualTo: best, using: &typer)
      }
    }

    // Choices in disjunctions have a total order.
    return explorations.first?.1
  }

  /// Discharges `g`, which is an overload constraint.
  private mutating func solve(overload g: GoalIdentity) -> Solution? {
    let k = goals[g] as! OverloadConstraint

    var explorations: [ExplorationResult<NameResolutionCandidate>] = []
    for choice in k.candidates {
      let equality = EqualityConstraint(lhs: k.type, rhs: choice.type, site: k.site)
      log("- pick: \(program.show(equality))")

      explore(choice: choice, updating: &explorations) { [best] (fork, typer, pick) in
        let subgoal = fork.insert(fresh: equality)
        fork.outcomes[g] = fork.delegate([subgoal])
        fork.nameBindings[k.subject] = choice.reference
        return fork.solution(betterThanOrEqualTo: best, using: &typer)
      }
    }

    // No result if all choices led to solutions more expensive than the best found so far.
    if explorations.isEmpty {
      return nil
    }

    // Otherwise, identify the right choice.
    let scopeOfUse = program.parent(containing: k.subject.identity)
    let least = explorations.leastElement { (a, b) in
      program.isPreferred(a.choice, over: b.choice, in: scopeOfUse)
    }

    if let (_, s) = least {
      return s
    } else {
      var s = explorations[0].solution
      switch k.subject {
      case .name(let n):
        s.add(.init(.error, "ambiguous use of '\(program[n].name.value)'", at: k.site))
      case .elidedCallOperator(let n):
        s.add(.init(.error, "ambiguous use of '\(Name(program[n].style))'", at: k.site))
      }
      return s
    }
  }

  /// The result of exploring a particular choice while discharging a disjunction.
  private typealias ExplorationResult<Choice> = (choice: Choice, solution: Solution)

  /// Discharges the remaining constraints in a fork of `self`, updating `solutions` with the
  /// result of this exploration.
  ///
  /// The current state of `self` is copied into a new solver that is passed to `solve` along with
  /// `choice` and a projection of the typer being used by `self`. `solve` is meant to configure
  /// the fork with constraints and penalties associated with `choice`. Once configured, the fork
  /// is used to solve all remaining constraint. If a solution is produced, it is compared with the
  /// contents of `solutions` to either replace this contents if a better solution or extend it if
  /// the new solution is equivalent/incomparable to the others.
  private mutating func explore<Choice>(
    choice: Choice, updating solutions: inout [ExplorationResult<Choice>],
    _ solve: (inout Self, inout Typer, Choice) -> Solution?
  ) {
    var fork = Self(forking: self)
    if let s = fork.indenting({ (s) in solve(&s, &typer, choice) }) {
      if s.score < best {
        best = s.score
        solutions = [(choice, s)]
      } else {
        solutions.append((choice, s))
      }
    }
  }

  /// Creates a solution with the current state.
  private mutating func formSolution() -> Solution? {
    if current > best { return nil }

    // Flatten the substitution table.
    let optimizedSubstitutions = substitutions.optimized()

    // Collect diagnostics for all outstanding failures.
    var diagnostics = DiagnosticSet()
    for g in 0 ..< rootCount {
      if let f = outcomes.diagnosticBuilder(g) {
        f(optimizedSubstitutions, outcomes, &typer, &diagnostics)
      }
    }

    // Failures to assign unification variables are diagnosed only once and only if no other
    // diagnostic was reported by the solver.
    var failureDiagnosed = diagnostics.containsError

    // Reify the types inferred for all visited trees.
    var reifiedTypeAssignments = Solution.TypeAssignments(minimumCapacity: typeAssignments.count)
    for (n, t) in typeAssignments {
      let u = program.types.reify(t, applying: optimizedSubstitutions, withVariables: .kept)
      if u[.hasVariable] && !failureDiagnosed {
        diagnostics.insert(program.notEnoughContext(n))
        failureDiagnosed = true
      }
      reifiedTypeAssignments[n] = u
    }

    // Reify the types inferred for all elaborations.
    var reifiedElaborations = Solution.Elaborations(minimumCapacity: elaborations.count)
    for (n, e) in elaborations {
      let w = program.types.reify(e, applying: optimizedSubstitutions, withVariables: .kept)
      if w.hasVariable && !failureDiagnosed {
        diagnostics.insert(program.notEnoughContext(n.erased))
        failureDiagnosed = true
      }
      reifiedElaborations.append((n, w))
    }

    return Solution(
      substitutions: optimizedSubstitutions,
      typeAssignments: reifiedTypeAssignments,
      nameBindings: nameBindings,
      elaborations: reifiedElaborations,
      argumentElaborations: argumentElaborations,
      diagnostics: diagnostics,
      penalties: current.penalties)
  }

  /// Assumes that `t` is assigned to `u`.
  private mutating func assume(_ t: TypeVariable.ID, equals u: AnyTypeIdentity) {
    log("- assume: " + program.format("%T = %T", [t.erased, u]))
    substitutions.assign(u, to: t)
    refresh()
  }

  /// Refresh constraints containing type variables that have been assigned.
  private mutating func refresh() {
    // Nothing to do if the stale set is empty.
    if stale.isEmpty { return }

    var end = stale.count
    for i in (0 ..< stale.count).reversed() {
      var changed = false
      goals[stale[i]].update { (t) in
        let u = typer.program.types.reify(t, applying: substitutions, withVariables: .kept)
        if t != u { changed = true }
        return u
      }

      if changed {
        log("- refresh: " + program.show(goals[stale[i]]))
        fresh.append(stale[i])
        stale.swapAt(i, end - 1)
        end -= 1
      }
    }
    stale.removeSubrange(end...)
  }

  /// Transforms all stale coercion and widening constraints into equality constraints, selecting
  /// upper/lower bounds using to the current type assignments.
  private mutating func refreshCoercionAndWideningConstraints() {
    // Nothing to do if the stale set is empty.
    if stale.isEmpty { return }

    var end = stale.count
    for i in (0 ..< stale.count).reversed() {
      switch goals[stale[i]] {
      case let k as CoercionConstraint:
        outcomes[stale[i]] = simplify(k)
      case let k as WideningConstraint:
        outcomes[stale[i]] = simplify(k)
      default:
        continue
      }
      stale.swapAt(i, end - 1)
      end -= 1
    }

    stale.removeSubrange(end...)
  }

  /// Inserts `gs` into the fresh set and return their identities.
  @discardableResult
  private mutating func insert<T: Collection<any Constraint>>(fresh gs: T) -> [GoalIdentity] {
    gs.reversed().map({ (g) in insert(fresh: g) })
  }

  /// Inserts `k` into the fresh set and returns its identity.
  private mutating func insert(fresh k: any Constraint) -> GoalIdentity {
    let g = goals.count
    goals.append(k)
    if k.isTrivial && false {
      outcomes.append(.success)
    } else {
      outcomes.append(.pending)
      fresh.append(g)
    }
    return g
  }

  /// Schedules `k` to be solved in the future and returns its identity.
  private mutating func schedule(_ k: Constraint) -> GoalIdentity {
    log("- schedule: \(program.show(k))")
    return insert(fresh: k)
  }

  /// Reschedules `g` to be solved once the solver has inferred more information about at least one
  /// of the free variables occurring in `g`.
  private mutating func postpone(_ g: GoalIdentity) -> GoalOutcome {
    stale.append(g)
    return .pending
  }

  /// Returns the splitting of a goal into `subgoals`, reporting each of failure individually.
  private func delegate(_ subgoals: [GoalIdentity]) -> GoalOutcome {
    .forward(subgoals) { (substitutions, outcomes, typer, diagnostics) in
      outcomes.diagnoseFailures(in: subgoals, into: &diagnostics, using: substitutions, &typer)
    }
  }

  /// Returns the result of calling `action` on a projection of `self` where `indentation` has been
  /// incremented if logging is enabled.
  private mutating func indenting<T>(_ action: (inout Self) -> T) -> T {
    if indentation < 0 {
      return action(&self)
    } else {
      indentation += 1
      defer { indentation -= 1 }
      return action(&self)
    }
  }

  /// Logs a line of text to the standard output iff logging is enabled.
  private func log(_ line: @autoclosure () -> String) {
    if indentation < 0 { return }
    print(String(repeating: "  ", count: indentation) + line())
  }

  /// Logs `o` to the standard output iff loggig is enabled.
  private func log(outcome o: GoalOutcome) {
    log({
      switch o {
      case .pending: "- defer"
      case .success: "- ok"
      case .failure: "- fail"
      case .forward: "- forward"
      }
    }())
  }

}

/// A closure reporting diagnostics of a goal's failure into `ds`, using `ss` to reify types that
/// are defined in the program typed by `tp`, and reading the outcome of other goals from `os`.
private typealias DiagnoseFailure = (
  _ ss: SubstitutionTable,
  _ os: [GoalOutcome],
  _ tp: inout Typer,
  _ ds: inout DiagnosticSet
) -> Void

/// The identity of a goal.
private typealias GoalIdentity = Int

/// The outcome of a goal.
private enum GoalOutcome {

  /// The goal hasn't been processed yet.
  case pending

  /// The goal was discharged.
  case success

  /// The goal was unsatisfiable.
  ///
  /// The payload contains a function producing a diagnostic of the failure.
  case failure(DiagnoseFailure)

  /// The goal was split into sub-goals.
  ///
  /// The payload contains the identity of the sub-goals and a function producing a diagnostic of
  /// the failure in case one of the sub-goals is unsatisfiable.
  case forward([GoalIdentity], DiagnoseFailure)

  /// `true` iff `self` is `.pending`
  var isPending: Bool {
    if case .pending = self { true } else { false }
  }

}

/// The execution status of an instance of a solving thread.
private enum SolverStatus {

  /// The thread will be fetching the next goal to discharge.
  case running

  /// The thread has been canceled because it cannot produce a viable solution.
  case canceled

  /// The thread has terminated with a solution.
  case terminated(Solution)

}

extension [GoalOutcome] {

  /// Returns `true` iff `g` has failed.
  fileprivate func failed(_ g: GoalIdentity) -> Bool {
    switch self[g] {
    case .failure:
      return true
    case .forward(let gs, _):
      return gs.contains(where: failed(_:))
    default:
      return false
    }
  }

  /// If `g` has failed, returns the function producing its diagnostic.
  fileprivate func diagnosticBuilder(_ g: GoalIdentity) -> DiagnoseFailure? {
    switch self[g] {
    case .pending, .success:
      return nil
    case .failure(let f):
      return f
    case .forward(let gs, let f):
      return gs.contains(where: failed(_:)) ? f : nil
    }
  }

  /// Calls the diagnostic builder of all the failed goals in `gs` with the given arguments.
  fileprivate func diagnoseFailures<S: Sequence<GoalIdentity>>(
    in gs: S, into ds: inout DiagnosticSet,
    using substitutions: SubstitutionTable, _ typer: inout Typer
  ) {
    for g in gs {
      if let f = diagnosticBuilder(g) {
        f(substitutions, self, &typer, &ds)
      }
    }
  }

}
