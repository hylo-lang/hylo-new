import Utilities

/// This file implements the bulk of the logic related to conformance synthesization, which is the
/// mechanism the compiler uses to automate the implementation of some trait requirements.
///
/// Synthesized requirement implementations are generated as the body of the "interfaces" that are
/// gathered in witness tables. As a result, their signature is slightly different from that of the
/// requirement they satisfy. In particular, they take the table that contains them as their first
/// parameter. For instance, in the case of `Deinitializable.deinit(:)`:
///
///     fun deinit(%p0: let Deinitializable<Self>, %p1: sink Self, %p2: set Void)
///
/// This arrangement implies that `%p1` (and not `%p0`) corresponds to the binding spelled `self`
/// in Hylo sources. As usual, the last parameter correspond to the return value.

extension IREmitter {

  /// Generates the body of `f`, which is a synthesized implementation of a trait requirement.
  ///
  /// Nothing is done if `f` has already been defined. Otherwise, it is defined by applying the
  /// operation that `f` represents to each stored member of its receiver. `isTrivial` is `true`
  /// iff the conformance for which `f` is defined is transitively synthetic, i.e., does not
  /// involve any user code.
  ///
  /// Each stored members is assumed conforming to the trait of which `f` implements a requirement
  /// in the scope associated with `f`'s anchor.
  internal mutating func implementSynthesizedFunction(_ f: IRFunction.ID, isTrivial: Bool) {
    guard case .synthesized(let d, let a) = program[module].ir[f].name else { return }

    // `f` is the implementation of a trait requirement. The first parameter of `f` witnesses the
    // conformance of the operation's receiver (i.e., `self` in sources) to the trait defining
    // the requirement whereas the receiver is the second operator.
    switch d {
    case program.standardLibraryDeclaration(.deinitializableDeinit):
      implementSynthesizedDeinitializer(f, for: a, isTrivial: isTrivial)
    case program.standardLibraryDeclaration(.movableTakeValueSet):
      implementSynthesizedTakeValue(f, for: a, isTrivial: isTrivial)
    case program.standardLibraryDeclaration(.movableTakeValueInout):
      implementSynthesizedTakeValue(f, for: a, isTrivial: isTrivial)
    case program.standardLibraryDeclaration(.copyableCopy):
      implementSynthesizedCopy(f, for: a, isTrivial: isTrivial)
    default:
      program.unexpected(d)
    }
  }

  // MARK: Synthesized deinitializers

  /// Generates the body of `f`, which is a synthesized implementation of a deinitializer in a
  /// conformance instantiated with `a`.
  ///
  /// `f` has the following signature (ignoring possible type parameters):
  ///
  ///     fun f(
  ///       %p0: let Deinitializable<Self>,   // projecting table
  ///       %p1: sink Self,                   // receiver
  ///       %p3: set Void                     // return value
  ///     )
  ///
  /// The receiver is instance of a struct or enum whose declaration is visible from `self.module`.
  /// `a` maps the `Self` parameter of conformed trait to the receiver's type.
  ///
  /// Nothing is done if `f` has already a body. Otherwise, it is defined by deinitializing each
  /// stored member of its receiver. `isTrivial` is `true` iff the conformance for which `f` is
  /// defined is transitively synthetic, in which case the implementation only marks `source` as
  /// being deinitialized.
  private mutating func implementSynthesizedDeinitializer(
    _ f: IRFunction.ID, for a: TypeArguments, isTrivial: Bool
  ) {
    // Nothing to do if the function has already been defined.
    if program[module].ir[f].isDefined { return }

    let ps = program[module].ir[f].signature.termParameters
    assert(ps.count == 3)

    defining(f, at: program[module].ir[f].anchor) { (me) in
      if isTrivial {
        me._assume_state(.parameter(1), initialized: false)
      } else {
        // `%p1` is instance of a skolem abstracting over `t`.
        let t = me.program.types.substitute(a, in: ps[1].type)
        let s = me._place_cast(.parameter(1), as: .sink, t)
        me._emitDeinitializeMemberwise(.init(s, instanceOf: t))
      }

      me._assume_state(me.currentFunction.returnRegister!, initialized: true)
      me._return()
    }
  }

  /// Generates IR deinitializing each individual part of `source`.
  ///
  /// - Requires: `source` is instance of a type whose definition is visible from `self.module`.
  internal mutating func _emitDeinitializeMemberwise(_ source: TypedIRValue<AnyTypeIdentity>) {
    let (base, a) = program.types.seenAsBaseTypeApplication(source.type)
    switch program.types.tag(of: base) {
    case Struct.self:
      let d = program.types[program.types.castUnchecked(base, to: Struct.self)].declaration
      _emitDeinitializeMemberwise(source.value, instanceOf: d, instantiatedWith: a)

    case Enum.self:
      let d = program.types[program.types.castUnchecked(base, to: Enum.self)].declaration
      _emitDeinitializeMemberwise(source.value, instanceOf: d, instantiatedWith: a)

    default:
      let t = program.show(source.type)
      unimplemented("synthetic implementation of 'Deinitializable.deinit(:)' for '\(t)'")
    }
  }

  /// Generates IR deinitializing each individual part of `source`, which is an instance of the
  /// type declared by `d` applied to `a`.
  ///
  /// - Requires: `source` is instance of a type whose definition is visible from `self.module`.
  private mutating func _emitDeinitializeMemberwise(
    _ source: IRValue, instanceOf d: StructDeclaration.ID, instantiatedWith a: TypeArguments
  ) {
    var properties: [AnyTypeIdentity] = []
    program.forEachStoredProperty(of: d) { (m, _) in
      let t = program.dealiasedType(assignedTo: m, assuming: RemoteType.self)
      let u = program.types.substitute(a, in: program.types[t].projectee)
      properties.append(program.types.dealiased(u))
    }

    let t = program.types.demand(Tuple(properties))
    let s = _place_cast(source, as: .sink, t)
    _ = _emitDeinitializeParts(.init(s, instanceOf: t))
  }

  /// Generates IR deinitializing each individual part of `source`, which is an instance of the
  /// type declared by `d` applied to `a`.
  ///
  /// - Requires: `source` is instance of a type whose definition is visible from `self.module`.
  private mutating func _emitDeinitializeMemberwise(
    _ source: IRValue, instanceOf d: EnumDeclaration.ID, instantiatedWith a: TypeArguments
  ) {
    assert(program[d].representation == nil)
    let cases = Array(program.collect(EnumCaseDeclaration.self, in: program[d].members))
    let successors = cases.map({ _ in _addBlock() })
    let end = _addBlock()

    let tag = _enum_tag(source)
    _switch(on: tag, to: successors)
    for i in successors.indices {
      setInsertionPoint(.end(of: successors[i]))
      let t = program.withTyper(typing: module, { (tp) in tp.underlyingType(of: cases[i]) })
      let u = program.types.substitute(a, in: t)
      let x = _case(cases[i], of: source)
      let y = _place_cast(x, as: .sink, u)
      _emitDeinitialize(y)
      _br(end)
    }

    setInsertionPoint(.end(of: end))
  }

  // MARK: Synthesized move

  /// Generates the body of `f`, which is a synthesized implementation of a move operation in a
  /// conformance instantiated with `a`.
  ///
  /// `f` has the following signature (ignoring possible type parameters):
  ///
  ///     fun f(
  ///       %p0: let Movable<Self>,           // projecting table
  ///       %p1: {set|inout} Self,            // target (aka receiver)
  ///       %p2: sink Self,                   // source
  ///       %p3: set Void                     // return value
  ///     )
  ///
  /// The receiver is instance of a struct or enum whose declaration is visible from `self.module`.
  /// `a` maps the `Self` parameter of conformed trait to the receiver's type.
  ///
  /// Nothing is done if `f` has already been defined. Otherwise, it is defined by moving each
  /// stored member of its receiver. `isTrivial` is `true` iff the conformance for which `f` is
  /// defined is transitively synthetic. In this case, the implementation performs a byte copy of
  /// `source` into `target` and marks the former as being deinitialized.
  private mutating func implementSynthesizedTakeValue(
    _ f: IRFunction.ID, for a: TypeArguments, isTrivial: Bool
  ) {
    // Nothing to do if the function has already been defined.
    if program[module].ir[f].isDefined { return }

    let ps = program[module].ir[f].signature.termParameters
    assert(ps.count == 4)
    assert(ps[1].type == ps[2].type, "source and destination types must equal")

    defining(f, at: program[module].ir[f].anchor) { (me) in
      // `%p1` and `%p2` are instances of a skolem abstracting over `t`.
      let t = me.program.types.substitute(a, in: ps[1].type)
      let source = me._place_cast(.parameter(2), as: .sink, t)
      let target = me._place_cast(.parameter(1), as: ps[1].access, t)

      if isTrivial {
        me._emitTrivialCopy(source, to: target)
        me._assume_state(source, initialized: false)
      } else {
        me._emitMoveMemberwise(ps[1].access, .init(source, instanceOf: t), to: target)
      }

      me._assume_state(me.currentFunction.returnRegister!, initialized: true)
      me._return()
    }
  }

  /// Generates IR moving each individual part of `source` to `target`, which are instances of the
  /// same type.
  ///
  /// The value of `semantics` defines the type of move to emit:
  /// - `.set` emits move-initialization, assuming `target` is uninitialized.
  /// - `.inout` emits move-assignment, assuming `target` is initialized.
  ///
  /// - Requires: `source` is instance of a type whose definition is visible from `self.module`.
  private mutating func _emitMoveMemberwise(
    _ semantics: AccessEffect, _ source: TypedIRValue<AnyTypeIdentity>, to target: IRValue
  ) {
    let (base, a) = program.types.seenAsBaseTypeApplication(source.type)
    switch program.types.tag(of: base) {
    case Struct.self:
      let d = program.types[program.types.castUnchecked(base, to: Struct.self)].declaration
      _emitMoveMemberwise(semantics, source.value, to: target, instanceOf: d, instantiatedWith: a)

    default:
      let t = program.show(source.type)
      unimplemented("synthetic implementation of 'Movable.take_value(from:)' for '\(t)'")
    }
  }

  /// Generates IR moving each individual part of `source` to `target`, which are instances of the
  /// type declared by `d` applied to `a`.
  ///
  /// The value of `semantics` defines the type of move to emit:
  /// - `.set` emits move-initialization, assuming `target` is uninitialized.
  /// - `.inout` emits move-assignment, assuming `target` is initialized.
  ///
  /// - Requires: `source` is instance of a type whose definition is visible from `self.module`.
  private mutating func _emitMoveMemberwise(
    _ semantics: AccessEffect, _ source: IRValue, to target: IRValue,
    instanceOf d: StructDeclaration.ID, instantiatedWith a: TypeArguments
  ) {
    var isEmpty = true
    program.forEachStoredProperty(of: d) { (m, _) in
      let t = program.dealiasedType(assignedTo: m, assuming: RemoteType.self)
      let u = program.types.substitute(a, in: program.types[t].projectee)
      let s = _property(DeclarationIdentity(m), of: source, as: u)
      let d = _property(DeclarationIdentity(m), of: target, as: u)
      _emitMove(semantics, s, to: d)
      isEmpty = false
    }

    if isEmpty {
      _assume_state(source, initialized: false)
      if semantics == .set {
        _assume_state(target, initialized: true)
      }
    }
  }

  // MARK: Synthesized copy

  /// Generates the body of `f`, which is a synthesized implementation of a copy operation in a
  /// conformance instantiated with `a`.
  ///
  /// `f` has the following signature (ignoring possible type parameters):
  ///
  ///     fun f(
  ///       %p0: let Copyable<Self>,          // projecting table
  ///       %p1: let Self,                    // source (aka receiver)
  ///       %p2: set Self                     // target
  ///     )
  ///
  /// The receiver is instance of a struct or enum whose declaration is visible from `self.module`.
  /// `a` maps the `Self` parameter of conformed trait to the receiver's type.
  ///
  /// Nothing is done if `f` has already been defined. Otherwise, it is defined by copying each
  /// stored member of its receiver. `isTrivial` is `true` iff the conformance for which `f` is
  /// defined is transitively synthetic. In this case, the implementation performs a byte copy of
  /// `source` into `target`.
  private mutating func implementSynthesizedCopy(
    _ f: IRFunction.ID, for a: TypeArguments, isTrivial: Bool
  ) {
    // Nothing to do if the function has already been defined.
    if program[module].ir[f].isDefined { return }

    let ps = program[module].ir[f].signature.termParameters
    assert(ps.count == 3)
    assert(ps[1].type == ps[2].type, "source and destination types must equal")

    defining(f, at: program[module].ir[f].anchor) { (me) in
      // `%p1` and `%p2` are instances of a skolem abstracting over `t`.
      let t = me.program.types.substitute(a, in: ps[1].type)
      let source = me._place_cast(.parameter(1), as: .let, t)
      let target = me._place_cast(.parameter(2), as: .set, t)

      if isTrivial {
        me._emitTrivialCopy(source, to: target)
      } else {
        me._emitCopyMemberwise(.init(source, instanceOf: t), to: target)
      }

      me._return()
    }
  }

  /// Generates IR copying each individual part of `source` to `target`, which are instances of the
  /// same type.
  ///
  /// - Requires: `source` is instance of a type whose definition is visible from `self.module`.
  private mutating func _emitCopyMemberwise(
    _ source: TypedIRValue<AnyTypeIdentity>, to target: IRValue
  ) {
    let (base, a) = program.types.seenAsBaseTypeApplication(source.type)
    switch program.types.tag(of: base) {
    case Struct.self:
      let r = program.types[program.types.castUnchecked(base, to: Struct.self)].declaration
      _emitCopyMemberwise(source.value, to: target, instanceOf: r, instantiatedWith: a)

    default:
      let t = program.show(source.type)
      unimplemented("synthetic implementation of 'Copyable.copy(:)' for '\(t)'")
    }
  }

  /// Generates IR moving each individual part of `source` to `target`, which are instances of the
  /// type declared by `d` applied to `a`.
  ///
  /// - Requires: `source` is instance of a type whose definition is visible from `self.module`.
  private mutating func _emitCopyMemberwise(
    _ source: IRValue, to target: IRValue, instanceOf d: StructDeclaration.ID,
    instantiatedWith a: TypeArguments
  ) {
    // Are we synthesizing the copy operator of an integer type?
    if program.isStandardLibraryIntegerDeclaration(d) {
      _emitTrivialCopy(source, to: target)
      return
    }

    var isEmpty = true
    program.forEachStoredProperty(of: d) { (m, _) in
      let t = program.dealiasedType(assignedTo: m, assuming: RemoteType.self)
      let u = program.types.substitute(a, in: program.types[t].projectee)
      let s = _property(DeclarationIdentity(m), of: source, as: u)
      let d = _property(DeclarationIdentity(m), of: target, as: u)
      _emitCopy(s, to: d)
      isEmpty = false
    }

    if isEmpty {
      _assume_state(target, initialized: true)
    }
  }

  // MARK: Built-in tuple conformances

  // Synthesized requirements of structural types do not have a declaration in sources (which is
  // why they are called built-in) and are introduced on demand. A conformance is generated as a
  // generic function `f` of type `<T...> P<T> => ... => P<A>`, where `A` is a structural type
  // (e.g., a tuple) composed of instances of the types in `T...`, and `P` is the trait for which
  // a conformance is synthesized. The arguments for each `P<T>` are captured by the witnes table
  // projected by `f` (as for other conditional conformances) so that they can be accessed from
  // requirement implementations.
  //
  // The following snippet illustrates with the signatures of a conformance projecting instances
  // of `Deinitializable` for tuples of two distinct elements.
  //
  //     fun $synthesized[Deinitializable for Self: {T0, T1}]<T0, T1>(
  //       %p0: let Deinitializable<T0>,
  //       %p1: let Deinitializable<T1>
  //     ) let <: Deinitializable<{T0, T1}>
  //
  //     fun $synthesized[Deinitializable.deinit for Self: {T0, T1}]<T0, T1>(
  //       %p0: let Deinitializable<Self>,
  //       %p1: sink Self,
  //       %p2: set Void
  //     )
  //
  // Synthesized conformances of structural types are always introduced as generic definitions,
  // even if they are defined for a concrete type. This approach ensures that the same definition
  // can be used from two call with different implicit contexts.

  /// Generates the body of `f`, which is a synthesized implementation of a trait requirement for
  /// the conformance of a tuple.
  ///
  /// Nothing is done if `f` has already been defined. Otherwise, it is defined by applying the
  /// operation that `f` represents to each stored member of its receiver.
  internal mutating func implementBuiltinTupleMember(
    _ f: IRFunction.ID, satisfying d: DeclarationIdentity, for a: TypeArguments
  ) {
    switch d {
    case program.standardLibraryDeclaration(.deinitializableDeinit):
      implementBuiltinTupleDeinitializer(f, for: a)
    case program.standardLibraryDeclaration(.movableTakeValueSet):
      implementBuiltinTupleTakeValue(f, for: a)
    case program.standardLibraryDeclaration(.movableTakeValueInout):
      implementBuiltinTupleTakeValue(f, for: a)
    case program.standardLibraryDeclaration(.copyableCopy):
      implementBuiltinTupleCopy(f, for: a)
    default:
      program.unexpected(d)
    }
  }

  /// Generates the body of `f`, which is a synthesized implementation of a deinitializer in a
  /// conformance instantiated with `a` for a tuple.
  ///
  /// `f` has the following signature:
  ///
  ///     fun f<T...>(
  ///       %p0: let Deinitializable<Self>,   // projecting table
  ///       %p1: sink Self,                   // receiver
  ///       %p3: set Void                     // return value
  ///     )
  ///
  /// The receiver is instance of a tuple composed of types in `T`.
  ///
  /// Nothing is done if `f` has already a body. Otherwise, it is defined by deinitializing each
  /// member using a corresponding conformance read from the captures of `%p0`.
  private mutating func implementBuiltinTupleDeinitializer(
    _ f: IRFunction.ID, for a: TypeArguments
  ) {
    // Nothing to do if the function has already been defined.
    if program[module].ir[f].isDefined { return }

    let ps = program[module].ir[f].signature.termParameters
    assert(ps.count == 3)

    defining(f, at: program[module].ir[f].anchor) { (me) in
      let t = me.program.types.substitute(a, in: ps[1].type)
      let u = me.program.types.cast(t, to: Tuple.self)!
      let source = me._place_cast(.parameter(1), as: .sink, t)

      // Accesses the witnesses of each member.
      let tables = me._builtinConformanceArguments(witnessing: .deinitializable)

      // Deinitialize each member individually.
      for (i, m) in me.program.types[u].enumerated() {
        let x = me._subfield(source, at: [i])
        me._emitDeinitializeWhole(x, usingNonTrivialConformance: tables[m]!)
      }

      // Handle empty tuples.
      if me.program.types[u].isEmpty {
        me._assume_state(source, initialized: false)
      }

      me._assume_state(me.currentFunction.returnRegister!, initialized: true)
      me._return()
    }
  }

  /// Generates the body of `f`, which is a synthesized implementation of a move operation in a
  /// conformance instantiated with `a` for a tuple .
  ///
  /// `f` has the following signature:
  ///
  ///     fun f<T...>(
  ///       %p0: let Movable<Self>,           // projecting table
  ///       %p1: {set|inout} Self,            // target (aka receiver)
  ///       %p2: sink Self,                   // source
  ///       %p3: set Void                     // return value
  ///     )
  ///
  /// The receiver is instance of a tuple composed of types in `T`.
  ///
  /// Nothing is done if `f` has already a body. Otherwise, it is defined by moving each member
  /// using a corresponding conformance read from the captures of `%p0`.
  private mutating func implementBuiltinTupleTakeValue(
    _ f: IRFunction.ID, for a: TypeArguments
  ) {
    // Nothing to do if the function has already been defined.
    if program[module].ir[f].isDefined { return }

    let ps = program[module].ir[f].signature.termParameters
    assert(ps.count == 4)
    assert(ps[1].type == ps[2].type, "source and destination types must equal")

    defining(f, at: program[module].ir[f].anchor) { (me) in
      let t = me.program.types.substitute(a, in: ps[1].type)
      let u = me.program.types.cast(t, to: Tuple.self)!
      let source = me._place_cast(.parameter(2), as: .sink, t)
      let target = me._place_cast(.parameter(1), as: ps[1].access, t)

      // Accesses the witnesses of each member.
      let tables = me._builtinConformanceArguments(witnessing: .movable)

      // Move each member individually.
      for (i, m) in me.program.types[u].enumerated() {
        let x = me._subfield(source, at: [i])
        let y = me._subfield(target, at: [i])
        me._emitMove(ps[1].access, x, to: y, usingNonTrivialConformance: tables[m]!)
      }

      // Handle empty tuples.
      if me.program.types[u].isEmpty {
        me._assume_state(source, initialized: false)
        me._assume_state(target, initialized: true)
      }

      me._assume_state(me.currentFunction.returnRegister!, initialized: true)
      me._return()
    }
  }

  /// Generates the body of `f`, which is a synthesized implementation of a copy operation in a
  /// conformance instantiated with `a` for a tuple .
  ///
  /// `f` has the following signature:
  ///
  ///     fun f<T...>(
  ///       %p0: let Movable<Self>,           // projecting table
  ///       %p1: let Self,                    // source (aka receiver)
  ///       %p2: set Self                     // target
  ///     )
  ///
  /// The receiver is instance of a tuple composed of types in `T`.
  ///
  /// Nothing is done if `f` has already a body. Otherwise, it is defined by copying each member
  /// using a corresponding conformance read from the captures of `%p0`.
  private mutating func implementBuiltinTupleCopy(
    _ f: IRFunction.ID, for a: TypeArguments
  ) {
    // Nothing to do if the function has already been defined.
    if program[module].ir[f].isDefined { return }

    let ps = program[module].ir[f].signature.termParameters
    assert(ps.count == 3)
    assert(ps[1].type == ps[2].type, "source and destination types must equal")

    defining(f, at: program[module].ir[f].anchor) { (me) in
      let t = me.program.types.substitute(a, in: ps[1].type)
      let u = me.program.types.cast(t, to: Tuple.self)!
      let source = me._place_cast(.parameter(1), as: .let, t)
      let target = me._place_cast(.parameter(2), as: .set, t)

      // Accesses the witnesses of each member.
      let tables = me._builtinConformanceArguments(witnessing: .copyable)

      // Copy each member individually.
      for (i, m) in me.program.types[u].enumerated() {
        let x = me._subfield(source, at: [i])
        let y = me._subfield(target, at: [i])
        me._emitCopy(x, to: y, usingNonTrivialConformance: tables[m]!)
      }

      // Handle empty tuples.
      if me.program.types[u].isEmpty {
        me._assume_state(target, initialized: true)
      }

      me._return()
    }
  }

  /// Returns a witness of the conformance of `t` to `p`.
  ///
  /// - Requires: `self.currentFunction` is a synthesized implementation of a trait requirement for
  ///   a built-in conformance and `t` is a type parameter of that implementation.
  private mutating func builtinTupleConformanceArgument(
    witnessing t: AnyTypeIdentity, is p: Program.StandardLibraryEntity
  ) -> IRValue {
    let i = currentFunction.signature.typeParameters.firstIndex(where: { (p) in p == t })!
    let w = program.typeOfWitness(of: t, is: p)
    return _witness_table_capture(i, of: .parameter(0), as: w)
  }

  /// Returns a table mapping each type parameter `self.currentFunction` to a witness of its
  /// conformance to `p`.
  ///
  /// The current function is a synthesized implementation of a trait requirement for a built-in
  /// conformance. The values of each witness in the returned dictionary are read from the captures
  /// of the first parameter, which denotes a witness table.
  private mutating func _builtinConformanceArguments(
    witnessing p: Program.StandardLibraryEntity
  ) -> [AnyTypeIdentity: IRValue] {
    currentFunction.signature.typeParameters.enumerated().reduce(into: [:]) { (tables, m) in
      let t = m.element.erased
      let w = program.typeOfWitness(of: t, is: p)
      tables[t] = _witness_table_capture(m.offset, of: .parameter(0), as: w)
    }
  }

}
