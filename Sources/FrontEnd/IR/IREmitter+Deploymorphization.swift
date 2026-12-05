import OrderedCollections
import StableCollections
import Utilities

extension IREmitter {

  /// Replaces calls to polymorphic functions in `f` with calls to monomorphic functions, using the
  /// given type witness arguments during existentialization.
  ///
  /// - Parameters:
  ///   - f: The function to depolymorphize.
  ///   - witnesses: A map a type to its to the corresponding term parameter representing its
  ///     witness at compile-time. This table is empty unless the method is called to finalize
  ///     the existentialization of `f` (see `existentialize(_:into:)`).
  internal mutating func depolymorphize(
    _ f: inout IRFunction, passing witnesses: consuming [AnyTypeIdentity: IRValue] = [:]
  ) {
    var work = Array(f.instructions())
    while let i = work.popLast() {
      switch f.tag(of: i) {
      case IRProperty.self:
        depolymorphize(f.castUnchecked(i, to: IRProperty.self), in: &f, reusing: &witnesses)
      case IRSubfield.self:
        depolymorphize(f.castUnchecked(i, to: IRSubfield.self), in: &f, reusing: &witnesses)
      case IRTypeApply.self:
        depolymorphize(f.castUnchecked(i, to: IRTypeApply.self), in: &f, reusing: &witnesses)
      case IRTypeWitness.self:
        depolymorphize(f.castUnchecked(i, to: IRTypeWitness.self), in: &f, reusing: &witnesses)
      case IRWitnessTable.self:
        depolymorphize(f.castUnchecked(i, to: IRWitnessTable.self), in: &f, reusing: &witnesses)
      default:
        continue
      }
    }

    // Close the `let` accesses that may have been opened to pass type witnesses.
    let ws: SortedSet<AnyInstructionIdentity> = witnesses.values.reduce(into: []) { (r, w) in
      if let us = f.uses[w] { r.formUnion(us.map(\.user)) }
    }
    f.closeOpenEndedRegions(in: ws)
  }

  /// Modifies `i` so that it uses a type witness of its source's type if necessary.
  ///
  /// This method has no effect unless `i` is projecting a part of a whole whose type depends on
  /// existentialized type parameters. In this case, `i` is modified to include a type witness
  /// describing its source.
  private mutating func depolymorphize<T: IRPart>(
    _ i: T.ID, in f: inout IRFunction,
    reusing witnesses: inout [AnyTypeIdentity: IRValue]
  ) {
    let s = f.at(i)

    // Nothing to do if the instruction has already been existentialized.
    if s.wholeWitness != nil { return }

    // Nothing to do if the whole isn't generic.
    let wholeType = f.type(of: s.whole)
    if program.types.parameters(freeIn: wholeType).isEmpty { return }

    let wholeWitness = lowering(before: i.erased, in: &f) { (me) in
      me._emitAccessTypeWitness(wholeType, reusing: &witnesses)
    }
    f.replace(i.erased, with: s.existentialized(readingOffsetsWith: wholeWitness))
  }

  /// Replaces uses of `i`, which are in `f`, with their existentialized forms, using `witnesses`
  /// to compute arguments to type parameters.
  ///
  /// This method replaces each use of `i` with an instruction that uses the existentialized form
  /// of the abstraction resulting from `i`. `witnesses` is a table mapping a type to the value of
  /// its witness. This table may be extended if new witnesses must be constructed to form the
  /// instructions replacing the uses of `i`.
  private mutating func depolymorphize(
    _ i: IRTypeApply.ID, in f: inout IRFunction,
    reusing witnesses: inout [AnyTypeIdentity: IRValue]
  ) {
    // Remove the instruction if it has no use.
    if f.uses[.register(i.erased), default: []].isEmpty {
      f.remove(i.erased)
      return
    }

    // Otherwise, replace the type application's arguments with type witnesses. The way in which
    // this substitution is done depends on the way the type application is used.
    switch f.at(i).callee {
    case .function(let c, _):
      let k = program[module].ir.identity(function: c)!
      depolymorphize(k, operandOf: i, in: &f, reusing: &witnesses)

    case .register(let c) where f.tag(of: c) == IRImplementation.self:
      let k = f.castUnchecked(c, to: IRImplementation.self)
      depolymorphize(k, operandOf: i, in: &f, reusing: &witnesses)

    default:
      unimplemented("first class function deploymorphization")
    }
  }

  /// Modifies `i` and/or its uses, which are in `f`, so that applications of 0-ary constructors
  /// are replaced with type witnesses.
  ///
  /// This method has no effect unless `i` is projecting the witness of a type resulting from the
  /// application of a 0-ary constructor. In this case, `i` is replaced with an access to the type
  /// witness that it computes, using existentialization to substitute type parameters.
  private mutating func depolymorphize(
    _ i: IRTypeWitness.ID, in f: inout IRFunction,
    reusing witnesses: inout [AnyTypeIdentity: IRValue]
  ) {
    let s = f.at(i)

    // Nothing to do if the constructor is not a constant.
    if !s.operands.isEmpty {
      assert(program.types.parameters(freeIn: s.constructor).isEmpty)
      return
    }

    // Otherwise, replaces `i` with an access to the witness that it computes.
    let w = lowering(before: i.erased, in: &f) { (me) in
      me._emitAccessTypeWitness(s.constructor, reusing: &witnesses)
    }
    f.replace(i.erased, with: w)
    f.remove(i.erased)
  }

  /// Replaces `i`, which is in `f`, with its existentialized form, using `witnesses` to compute
  /// arguments to type parameters.
  ///
  /// This method replaces `i` with an instruction forming a monomorphic witness table having the
  /// same entries and captures as the one formed by `i`, extended with an additional capture for
  /// each type argument. These captures are appended at the end of existing ones.
  private mutating func depolymorphize(
    _ i: IRWitnessTable.ID, in f: inout IRFunction,
    reusing witnesses: inout [AnyTypeIdentity: IRValue]
  ) {
    let s = f.at(i)

    // Nothing to do if neither the witness table nor any of its entries is generic.
    if s.arguments.isEmpty && !s.entries.contains(where: { (e) in polymorphicFunction(e) != nil }) {
      return
    }

    // Existentialized type parameters are laid out after other captures so that the indices of the
    // latter are not invalidated.
    var ws = Array(s.captures)
    lowering(before: i.erased, in: &f) { (me) in
      ws.append(contentsOf: me._emitAccessTypeWitnesses(s.arguments, reusing: &witnesses))
    }

    let entries = s.entries.map { (e) in
      // Is the entry implementing a function requirement with a polymorphic interface?
      guard let poly = polymorphicFunction(e) else { return e }

      // If the table isn't generic, then the entry is generic only over the parameters of the
      // requirement that it implements and its existentialized form presents the right interface.
      // Otherwise, the entry must be partially applied to the arguments captured by the table.
      if s.arguments.isEmpty {
        return functionReference(to: demandExistentialized(poly))
      } else {
        let p = definePartialApplicationExistentializing(entry: poly, in: s)
        return functionReference(to: p)
      }
    }

    let new = IRWitnessTable(
      instantiatedWith: [:], aggregating: entries, capturing: ws,
      as: s.witnessType,
      at: s.anchor)
    f.replace(i.erased, with: new)
  }

  /// Replaces uses of `i`, which is a type application of the polymorphic function `c`, with their
  /// existentialized forms.
  private mutating func depolymorphize(
    _ c: IRFunction.ID, operandOf i: IRTypeApply.ID, in f: inout IRFunction,
    reusing witnesses: inout [AnyTypeIdentity: IRValue]
  ) {
    let application = f.at(i)

    // Demand the declaration of the existentialized version of the callee. Note that the
    // definition of this function may not live in the same module as `f`.
    let poly = program[module].ir[c]
    let mono = demandExistentialized(poly)

    // Create an array with a type witness for each of the type argument passed to `i`. These
    // witnesses will be concatenated with the term arguments of each use application of `c`
    // instantiated by `i`.
    let ws = lowering(before: i.erased, in: &f) { (me) in
      me._emitAccessTypeWitnesses(application.arguments, reusing: &witnesses)
    }

    depolymorphize(
      usersOf: i, with: functionReference(to: mono),
      passing: ws, to: poly.signature.termParameters, in: &f)
  }

  /// Replaces uses of `i`, which is a type application of the implementation of a generic trait
  /// requirement read by `c`, with their existentialized forms.
  ///
  /// The entry of a witness table that implements a generic requirement is the existentialized
  /// form of an interface function, which accepts a type witness for each generic parameter of
  /// the requirement before its other parameters. Hence, `c` is replaced by an instruction reading
  /// the same entry with its existentialized type and each use of `i` is modified to pass the
  /// witnesses of the type arguments applied by `i`.
  private mutating func depolymorphize(
    _ c: IRImplementation.ID, operandOf i: IRTypeApply.ID, in f: inout IRFunction,
    reusing witnesses: inout [AnyTypeIdentity: IRValue]
  ) {
    let application = f.at(i)
    let source = f.at(c)

    // Compute the type of the existentialized implementation and the parameters of its lowered
    // form, including the return register of a function.
    let ts = application.arguments.parameters.map { (p) in
      program.types.demand(any: Metatype(inhabitant: p.erased))
    }
    let poly = program.types[program.types.seenAsTermAbstraction(source.interface)!]
    let mono = poly.withInputsModified { (ps) in
      ts.map({ (t) in Parameter(access: .let, type: t) }) + ps
    }
    let typeOfMono = program.types.demand(mono).erased

    var parameters = poly.inputs.map { (p) in
      IRParameter(type: p.type, access: p.access, declaration: nil)
    }
    if poly.style == .parenthesized {
      parameters.append(IRParameter(type: poly.output, access: .set, declaration: nil))
    }

    // Create an array with a type witness for each of the type argument passed to `i` and read
    // the existentialized implementation.
    let (ws, callee) = lowering(before: i.erased, in: &f) { (me) in
      let ws = me._emitAccessTypeWitnesses(application.arguments, reusing: &witnesses)
      let callee = me._implementation(source.requirement, in: source.table, as: typeOfMono)
      return (ws, callee)
    }

    // The access to the polymorphic implementation is left in place: it has no effect and it may
    // be in the work list of the caller.
    depolymorphize(usersOf: i, with: callee, passing: ws, to: parameters, in: &f)
  }

  /// Replaces each use of `i`, which is the type application of a polymorphic abstraction, with
  /// an application of `mono`, which is the existentialized form of that abstraction, and removes
  /// `i` from `f`.
  ///
  /// - Parameters:
  ///   - witnesses: witnesses for each type argument applied by `i`.
  ///   - parameters: The term parameters of the polymorphic abstraction's lowered form.
  private mutating func depolymorphize(
    usersOf i: IRTypeApply.ID, with mono: IRValue,
    passing witnesses: [IRValue], to parameters: [IRParameter], in f: inout IRFunction
  ) {
    for u in f.uses[.register(i.erased)]! {
      switch f.tag(of: u.user) {
      case IRApply.self where u.index == 0:
        // `i` is used as a callee in an ordinary function application.
        depolymorphize(
          polymorphicApplyUser: u.user, with: mono, passing: witnesses, to: parameters, in: &f)

      case IRProject.self where u.index == 0:
        depolymorphize(
          polymorphicProjectUser: u.user, with: mono, passing: witnesses, to: parameters, in: &f)

      default:
        unimplemented()
      }
    }

    // Remove the type application, now that all its uses have been replaced.
    f.remove(i.erased)
  }

  /// Replaces `user`, which is the application of a polymorphic abstraction, with an application
  /// of `mono`, which is the existentialized form of `user`'s callee.
  ///
  /// - Parameters:
  ///   - user: An `apply` instruction whose callee is the result of a `type_apply` instantiating
  ///     the polymorphic function, of which `mono`is the existentialization.
  ///   - mono: The value of an existentialized function.
  ///   - witnesses: witnesses for each type parameter in the original polymorphic function.
  ///   - parameters: The types of the term parameters of the polymorphic function.
  ///   - f: The function containing `user`.
  private mutating func depolymorphize(
    polymorphicApplyUser user: AnyInstructionIdentity, with mono: IRValue,
    passing witnesses: [IRValue], to parameters: [IRParameter], in f: inout IRFunction
  ) {
    let old = f.at(user) as! IRApply

    var xs = witnesses
    let result = lowering(before: user, in: &f) { (e) in
      for (a, p) in zip(old.arguments, parameters) {
        xs.append(e._emitCast(a, to: p.access, p.type))
      }
      let last = parameters.last!
      return e._emitCast(old.result, to: last.access, last.type)
    }

    f.replace(
      user,
      with: IRApply(callee: mono, arguments: xs, result: result, anchor: old.anchor))
  }

  /// Replaces `user`, which is the application of a polymorphic abstraction, with an application
  /// of `mono`, which is the existentialized form of `u`'s callee.
  ///
  /// This method is similar to `depolymorphize(polymorphicApplyUser:with:passing:to:in:)`, except
  /// that `user` is a `project` instruction rather than an `apply`.
  private mutating func depolymorphize(
    polymorphicProjectUser user: AnyInstructionIdentity, with mono: IRValue,
    passing witnesses: [IRValue], to parameters: [IRParameter], in f: inout IRFunction
  ) {
    let old = f.at(user) as! IRProject

    var xs = witnesses
    lowering(before: user, in: &f) { (e) in
      for (a, p) in zip(old.arguments, parameters) {
        xs.append(e._emitCast(a, to: p.access, p.type))
      }
    }

    let s = IRProject(
      callee: mono, arguments: xs, access: old.access, projectee: old.projectee,
      anchor: old.anchor)

    // Cast the result of the projection if necessary.
    let t = f.type(of: .register(user))
    if !t[.hasGenericParameter] {
      assert(t == f.resolved(s.type)!.type)
      f.replace(user, with: s)
    } else {
      let x = lowering(before: user, in: &f, { $0.insert(s) })!
      f.replace(
        user,
        with: IRPlaceCast(source: x, access: old.access, target: t, anchor: old.anchor))

      var m: [IRValue: Lifetime] = [:]
      var g = f.controlFlow()
      f.close(
        IRProject.self, x.register!,
        computingLivenessWith: &g,
        memoizingLifetimesInto: &m)
    }
  }

  /// Returns the function to which `v` refers iff `v` is a reference to a polymorphic function.
  private func polymorphicFunction(_ v: IRValue) -> IRFunction? {
    guard case .function(let n, _) = v else { return nil }
    let f = program[module].ir[program[module].ir.identity(function: n)!]
    return f.isMonomorphic ? nil : f
  }

  /// Returns the identity of the existentialized form of the polymorphic function `f`.
  private mutating func demandExistentialized(_ poly: IRFunction) -> IRFunction.ID {
    assert(!poly.isMonomorphic)

    // Has the function been existentialized already?
    let n = IRFunction.Name.existentialized(poly.name)
    if let i = program[module].ir.functions.index(forKey: n) {
      return i
    }

    // The existentialized form of the function takes generic parameters as type witnesses before
    // the term parameters of the polymorphic form.
    var ps: [IRParameter] = .init(
      minimumCapacity: poly.signature.typeParameters.count + poly.signature.termParameters.count)
    for p in poly.signature.typeParameters {
      let d = program.types[p].declaration.map(DeclarationIdentity.init(_:))
      let t = program.types.demand(any: Metatype(inhabitant: p.erased))
      ps.append(.init(type: t, access: .let, declaration: d))
    }

    ps.append(contentsOf: poly.signature.termParameters)
    let s = IRFunction.Signature(
      typeParameters: [], termParameters: ps, output: poly.signature.output)
    let mono = IRFunction(name: n, anchor: poly.anchor, signature: s)
    return program[module].ir.addFunction(mono)
  }

  /// Returns a partial application of `poly`, which is the generic interface of an implementation
  /// in `table`, to the type arguments captured by `table`.
  ///
  /// When a generic conformance declaration is existentialized, the entries stored in the witness
  /// table that is projected must be partially applied to the existentialized arguments to present
  /// the right interface. Consider the following to illustrate:
  ///
  ///     trait P { fun f() }
  ///     given w: <T> => T is P { fun f() {} }
  ///
  /// The implementation of `f` defined in `w` is generic over `T`, meaning that it has to be
  /// existentialized along with `w`. However, the resulting existentialized form takes one more
  /// term parameter than the signature of `f` advertises. Hence, we have to construct another
  /// function reading the argument that will be passed to this parameter from the captures of the
  /// existentialized witness table.
  private mutating func definePartialApplicationExistentializing(
    entry poly: IRFunction, in table: IRWitnessTable
  ) -> IRFunction.ID {
    // Existentialize the polymorphic function.
    let mono = demandExistentialized(poly)

    // The type parameters of the entry are those of the requirement that it implements, if any,
    // followed by those of the conformance declaration, which are captured by the table. The
    // former are not applied: their witnesses are passed by the callers of the interface.
    let types = poly.signature.typeParameters
    let k = types.count - table.arguments.count
    assert(types[k...].elementsEqual(table.arguments.parameters))

    // Declare the function forwarding the call to the existentialized function.
    var terms = types[..<k].map { (p) in
      let w = program.types.demand(any: Metatype(inhabitant: p.erased))
      let d = program.types[p].declaration.map(DeclarationIdentity.init(_:))
      return IRParameter(type: w, access: .let, declaration: d)
    }
    terms.append(contentsOf: poly.signature.termParameters)

    var applied = IRFunction(
      name: .applied(program[module].ir[mono].name, 0), // TODO compute a discriminator
      anchor: poly.anchor,
      signature: .init(typeParameters: [], termParameters: terms, output: poly.signature.output))

    // Define the body of that function.
    let entry = applied.addBlock()
    lowering(.end(of: entry), anchoredTo: poly.anchor, in: &applied) { (me) in
      var arguments: [IRValue] = []

      // The witness table is passed after the witnesses of the requirement's type parameters.
      let n = table.captures.count
      for i in 0 ..< k {
        arguments.append(.parameter(i))
      }
      for i in 0 ..< (types.count - k) {
        let w = me.program.types.demand(any: Metatype(inhabitant: types[k + i].erased))
        arguments.append(me._witness_table_capture(n + i, of: .parameter(k), as: w))
      }
      for i in k ..< terms.count {
        arguments.append(.parameter(i))
      }

      let callee = me.functionReference(to: mono)
      if poly.isSubscript {
        let x = me._project(callee, arguments, afterFormingAccesses: true)
        me._yield(x)
      } else {
        let r = arguments.removeLast()
        me._apply(callee, arguments, into: r, argumentAccesses: .formAndClose)
      }
      me._return()
    }

    // The projection and the accesses on its arguments end after the `yield`.
    if poly.isSubscript {
      applied.closeOpenEndedRegions()
    }

    return program[module].ir.addFunction(applied)
  }

  /// Emits the existentialized definition of `poly` into its existentialized form, adding the
  /// latter to the module if necessary.
  ///
  /// `poly` is a polymorphic function whose implementation is defined in the current module. Its
  /// existentialized form has not been defined yet, although it may have been declared.
  internal mutating func existentialize(_ poly: IRFunction) {
    let mono = demandExistentialized(poly)
    existentialize(poly, into: mono)
  }

  /// Emits the existentialized definition of `poly` into `m`.
  ///
  /// `poly` is a polymorphic function whose implementation is defined in the current module and
  /// `mono` identifies the existentialized form of this function and has not been defined yet.
  internal mutating func existentialize(_ poly: IRFunction, into mono: IRFunction.ID) {
    var target = program[module].ir[mono].move()
    assert(poly.isDefined && !target.isDefined, "existentialization already completed")

    /// The type parameters of the function being existentialized.
    let parameters = poly.signature.typeParameters

    /// A table mapping type parameters from the source to their corresponding term parameters in
    /// the existentialized translation.
    var witnesses: [AnyTypeIdentity: IRValue] = .init(
      uniqueKeysWithValues: parameters.enumerated().map({ (i, p) in (p.erased, .parameter(i)) }))

    /// A table for rewriting instructions.
    var properties = IRSubstitutionTable()
    for b in poly.blocks.addresses {
      properties[b] = target.addBlock()
    }
    for i in poly.signature.termParameters.indices {
      properties[IRValue.parameter(i)] = .parameter(i + parameters.count)
    }

    // Iterate over the basic blocks in such a way that definitions are visited before their uses.
    let dominance = DominatorTree(function: poly, controlFlow: poly.controlFlow())
    for b in dominance {
      for i in poly.instructions(in: b) {
        /// Where the next instruction should be inserted.
        let p = InsertionPoint.end(of: properties[b])

        switch poly.tag(of: i) {
        case IRAlloca.self:
          let s = poly.at(i) as! IRAlloca
          lowering(p, anchoredTo: s.anchor, in: &target) { (me) in
            // Gather the generic type parameters that occur free in type of the storage being
            // allocated. They should be defined by the function being existentialized.
            let ps = me.program.types.parameters(freeIn: s.storage)
            assert(ps.allSatisfy(parameters.contains(_:)))

            // If there isn't any generic parameter, we can simply copy the `alloca`. Otherwise,
            // we have to replace it with an `allocx` applied to a run-time type witness.
            if ps.isEmpty {
              properties[.register(i)] = me.insert(s)!
            } else {
              let w = me._emitAccessTypeWitness(s.storage, reusing: &witnesses)
              properties[.register(i)] = me._alloca(w, as: s.storage, alignment: s.alignment)
            }
          }

        default:
          let s = poly.at(i)
          lowering(p, anchoredTo: s.anchor, in: &target) { (me) in
            if let clone = me.insert(s.substituting(properties)) {
              properties[.register(i)] = clone
            }
          }
        }
      }
    }

    depolymorphize(&target, passing: witnesses)
    program[module].ir[mono].take(definition: target)
  }

}
