import Utilities

/// A diagnostic related to a region of Hylo source code.
public struct Diagnostic: Hashable, Sendable {

  /// The severity of a diagnostic.
  public enum Level: Hashable, Comparable, Sendable {

    /// A note.
    case note

    /// An error that does not prevent compilation.
    case warning

    /// An unrecoverable error that prevents compilation.
    case error

  }

  /// The level of the diagnostic.
  public let level: Level

  /// The main description of the diagnostic.
  ///
  /// The message should be general and able to stand on its own.
  public let message: String

  /// The source code or source position (if empty) identified as the cause of the error.
  public let site: SourceSpan

  /// The sub-diagnostics.
  public let notes: [Diagnostic]

  /// Creates a new diagnostic.
  ///
  /// - Requires: elements of `notes` have `self.level == .note`
  public init(
    _ level: Level, _ message: String, at site: SourceSpan, notes: [Diagnostic] = []
  ) {
    precondition(notes.allSatisfy({ (n) in n.level == .note }))
    self.level = level
    self.message = message
    self.site = site
    self.notes = notes
  }

  /// Returns a copy of `self` with the given level.
  public func `as`(_ level: Level) -> Self {
    .init(level, message, at: site, notes: notes)
  }

}

extension Diagnostic: Comparable {

  public static func < (l: Self, r: Self) -> Bool {
    let s = l.site
    let t = r.site

    if s.source != t.source {
      return s.source.name.lexicographicallyPrecedes(t.source.name)
    } else if s.start != t.start {
      return s.start < t.start
    } else if l.level != r.level {
      return l.level > r.level
    } else if l.message != r.message {
      return l.message.lexicographicallyPrecedes(r.message)
    } else {
      return l.notes.lexicographicallyPrecedes(r.notes)
    }
  }

}

extension Diagnostic: CustomStringConvertible {

  public var description: String {
    "\(site.gnuStandardText()): \(level): \(message)"
  }

}

extension Program {

  /// Returns an error diagnosing a missing mutation marker on the left-hand side of an assignment.
  internal func assignmentNotMarkedMutating(_ s: Assignment.ID) -> Diagnostic {
    let site = spanForDiagnostic(about: self[s].lhs)
    return .init(.error, "left-hand side of assignment must be marked for mutation", at: site)
  }

  /// Returns an error diagnosing an illegal function application.
  internal func cannotCall(
    _ e: ExpressionIdentity, typed f: AnyTypeIdentity, _ s: Call.Style
  ) -> Diagnostic {
    guard
      let n = cast(e, to: NameExpression.self),
      types.seenAsTermAbstraction(types.head(f)) != nil
    else { return cannotCall(f, s, at: self[e].site) }

    let x = self[n].name
    switch s {
    case .parenthesized:
      return .init(.error, "cannot call '\(x.value)' as a function", at: x.site)
    case .bracketed:
      return .init(.error, "cannot call '\(x.value)' as a subscript", at: x.site)
    }
  }

  /// Returns an error diagnosing an illegal function application.
  internal func cannotCall(
    _ f: AnyTypeIdentity, _ s: Call.Style, at site: SourceSpan
  ) -> Diagnostic {
    switch s {
    case .parenthesized:
      let m = format("cannot call value of type '%T' as a function", [f])
      return .init(.error, m, at: site)
    case .bracketed:
      let m = format("cannot call value of type '%T' as a subscript", [f])
      return .init(.error, m, at: site)
    }
  }

  /// Returns an error diagnosing an illegal bundle application.
  internal func cannotCall(
    _ f: AnyTypeIdentity, mutably isAppliedMutably: Bool, at site: SourceSpan
  ) -> Diagnostic {
    let x = isAppliedMutably ? "mutably" : "immutably"
    let m = format("cannot call bundle of type '%T' %S", [f, x])
    return .init(.error, m, at: site)
  }

  /// Returns an error diagnosing an invalid argument to a call.
  internal func cannotPass(
    argument t: AnyTypeIdentity, to u: AnyTypeIdentity, at site: SourceSpan
  ) -> Diagnostic {
    let m = format("cannot pass value of type '%T' to parameter '%T'", [t, u])
    return .init(.error, m, at: site)
  }

  /// Returns an error diagnosing an invalid type expression.
  internal func doesNotDenoteType(_ e: ExpressionIdentity) -> Diagnostic {
    .init(.error, "expression does not denote a type", at: spanForDiagnostic(about: e))
  }

  /// Returns an error indicating that `second` yields after `first` already did.
  internal func extraneousYield(
    _ second: IRYield.ID, first: IRYield.ID, in source: IRFunction
  ) -> Diagnostic {
    let a = span(source.at(first).anchor)
    let b = span(source.at(second).anchor)
    let n = Diagnostic(.note, "value already projected here", at: .empty(at: a.start))
    return .init(
      .error, "subscript cannot project more than once", at: .empty(at: b.start),
      notes: [n])
  }

  /// Returns an error indicating that a yield statement is missing.
  internal func missingYield(_ anchor: Anchor) -> Diagnostic {
    .init(.error, "subscript must yield before returning", at: span(anchor))
  }

  /// Returns an error diagnosing an invalid access on some lvalue.
  internal func illegalAccess(_ k: AccessEffect, at anchor: Anchor) -> Diagnostic {
    .init(.error, "illegal '\(k)' access", at: span(anchor))
  }

  /// Returns an error diagnosing an illegal occurrence of a loop control statement.
  internal func illegalLoopControl(_ s: LoopControl.ID) -> Diagnostic {
    let a = spanForDiagnostic(about: s)
    let s = String(describing: self[s].action)
    return .init(.error, "'\(s)' statement can only occur in a loop", at: a)
  }

  /// Returns an error diagnosing an invalid relocation.
  internal func illegalMove(at anchor: Anchor) -> Diagnostic {
    .init(.error, "illegal move", at: span(anchor))
  }

  /// Returns an error diagnosing an illegal non-empty capture list.
  internal func illegalCaptureList(at site: SourceSpan) -> Diagnostic {
    .init(.error, "declaration cannot have a non-empty capture list", at: site)
  }

  /// Returns an error diagnosing incompatible labels in a function or subscript application.
  internal func incompatibleLabels<S1: Sequence<String?>, S2: Sequence<String?>>(
    found: S1, expected: S2, at site: SourceSpan, as level: Diagnostic.Level = .error
  ) -> Diagnostic {
    let m = """
      incompatible labels: found '(\(ArgumentLabels(found)))', \
      expected '(\(ArgumentLabels(expected)))'
      """
    return .init(level, m, at: site)
  }

  /// Returns an error diagnosing incompatible numbers of elements in the matching of a tuple.
  internal func incompatibleTupleElementCount(
    found: Int, expected: Int, at site: SourceSpan
  ) -> Diagnostic {
    let m = """
      incompatible number of elements: found '(\(found))', expected '(\(expected))'
      """
    return .init(.error, m, at: site)
  }

  /// Returns an error diagnosing an invalid number of type arguments.
  internal func invalidTypeArguments(
    toApply entity: String, found: Int, expected: Int, at site: SourceSpan
  ) -> Diagnostic {
    assert(found != expected)
    return if found > 0 {
      .init(.error, "\(entity) expects \(expected) type argument(s); found \(found)", at: site)
    } else {
      .init(.error, "\(entity) expects \(expected) type argument(s)", at: site)
    }
  }

  /// Returns an error diagnosing an invalid redeclaration.
  internal func invalidRedeclaration(
    of n: Name, at site: SourceSpan, previousDeclarations: [SourceSpan] = []
  ) -> Diagnostic {
    let notes = previousDeclarations.map { (s) in
      Diagnostic(.note, "previous declaration here", at: s)
    }
    return .init(.error, "invalid redeclaration of '\(n)'", at: site, notes: notes)
  }

  /// Returns an error diagnosing a missing binding initializer.
  internal func missingBindingInitializer(_ d: BindingDeclaration.ID) -> Diagnostic {
    .init(.error, "binding declaration requires an initializer", at: .empty(at: self[d].site.end))
  }

  /// Returns an error diagnosing ambiguous implicit search results.
  internal func multipleGivenInstances(
    of t: AnyTypeIdentity, at site: SourceSpan
  ) -> Diagnostic {
    .init(.error, format("multiple given instance of '%T' in this scope", [t]), at: site)
  }

  /// Returns an error diagnosing an invalid coercion.
  internal func noCoercion(
    from t: AnyTypeIdentity, to u: AnyTypeIdentity, at site: SourceSpan,
    because notes: [Diagnostic] = []
  ) -> Diagnostic {
    .init(.error, format("no coercion from '%T' to '%T'", [t, u]), at: site, notes: notes)
  }

  /// Returns an error diagnosing an invalid conversion.
  internal func noConversion(
    from t: AnyTypeIdentity, to u: AnyTypeIdentity, at site: SourceSpan
  ) -> Diagnostic {
    .init(.error, format("no conversion from '%T' to '%T'", [t, u]), at: site)
  }

  /// Returns an error diagnosing a missing given instance.
  internal func noGivenInstance(
    of t: AnyTypeIdentity, at site: SourceSpan
  ) -> Diagnostic {
    .init(.error, format("no given instance of '%T' in this scope", [t]), at: site)
  }

  /// Returns an error diagnosing a failure to infer a type due to lacking context.
  internal func notEnoughContext(_ n: AnySyntaxIdentity) -> Diagnostic {
    .init(.error, "not enough context to infer a type", at: spanForDiagnostic(about: n))
  }

  /// Returns the error diagnosing when a synthetic trait implementation cannot be emitted.
  internal func noSyntheticImplementationYet<T: TypeIdentity>(
    of requirement: String, for t: T, at site: SourceSpan
  )  -> Diagnostic {
    .init(.error, """
      manual implementation of '\(requirement)' required for '\(show(t))';\
       automatic synthesis not supported yet.
      """, at: site)
  }

  /// Returns a error diagnosing that `f` is not inlinable due to recursion starting at `i`.
  internal func notInlinable(
    dueToRecursiveCall i: AnyInstructionIdentity, in f: IRFunction
  ) -> Diagnostic {
    .init(
      .error, "recursive function is not inlinable", at: span(f.anchor),
      notes: [.init(.note, "recursion starts here", at: span(f.at(i).anchor))])
  }

  /// Returns an error diagnosing a failure of implicit search.
  internal func noUniqueGivenInstance(
    of t: AnyTypeIdentity, found: [Typer.SummonResult], at site: SourceSpan
  ) -> Diagnostic {
    assert(found.count != 1)
    if found.isEmpty {
      return noGivenInstance(of: t, at: site)
    } else {
      return multipleGivenInstances(of: t, at: site)
    }
  }

  /// Returns an error diagnosing an undefined symbol.
  internal func undefinedSymbol(
    _ n: Name, memberOf t: AnyTypeIdentity? = nil, at site: SourceSpan
  ) -> Diagnostic {
    if let u = t {
      let message = if let m = types[u] as? Metatype {
        format("type '%T' has no static member '%S'", [m.inhabitant, n])
      } else {
        format("type '%T' has no member '%S'", [u, n])
      }

      // If `*/` occurs in a position where an operator was expected, it may be that the author
      // intended to close a block comment.
      var note: Diagnostic? = nil
      if (n.identifier == "*/") && (n.notation != .none) {
        note = .init(.note, "is that an unmatched block comment delimiter?", at: site)
      }

      return .init(.error, message, at: site, notes: Array(unwrapping: note))
    } else {
      return .init(.error, "undefined symbol '\(n)'", at: site)
    }
  }

  /// Returns an error diagnosing an undefined symbol.
  internal func undefinedSymbol(
    _ n: Parsed<Name>, memberOf t: AnyTypeIdentity? = nil
  ) -> Diagnostic {
    undefinedSymbol(n.value, memberOf: t, at: n.site)
  }

  /// Returns an error diagnosing about an unused value.
  internal func unusedValue<T: SyntaxIdentity>(
    _ n: T, instanceOf t: AnyTypeIdentity, level: Diagnostic.Level
  ) -> Diagnostic {
    unusedValue(of: t, level: level, at: spanForDiagnostic(about: n))
  }

  /// Returns a diagnostic about an unused value.
  internal func unusedValue(
    of t: AnyTypeIdentity, level: Diagnostic.Level, at site: SourceSpan
  ) -> Diagnostic {
    .init(level, format("unused value of type '%T'", [t]), at: site)
  }

  /// Returns an error reporting the illegal use of a consumed object.
  internal func useOfConsumedObject(at site: SourceSpan) -> Diagnostic {
    .init(.error, "use of consumed object", at: site)
  }

  /// Returns an error reporting the illegal use of a partially initialized object.
  internal func useOfPartialObject(at site: SourceSpan) -> Diagnostic {
    .init(.error, "use of partially initialized object", at: site)
  }

  /// Returns an error reporting the illegal use of an uninitialized object.
  internal func useOfUninitializedObject(at site: SourceSpan) -> Diagnostic {
    .init(.error, "use of uninitialized object", at: site)
  }

}
