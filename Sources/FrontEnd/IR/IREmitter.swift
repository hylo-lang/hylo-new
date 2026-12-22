import BigInt
import OrderedCollections
import StableCollections
import Utilities

/// A constructor of Hylo IR.
internal struct IREmitter {

  /// The module being lowered.
  internal let module: Module.ID

  /// The program containing the module being lowered.
  internal var program: Program

  /// The current insertion context.
  private var insertionContext: InsertionContext

  /// Creates an instance inserting IR in `m`, which is a module in `p`.
  ///
  /// - Requires: `m` is typed and `p` contains the standard library.
  internal init(insertingIn m: Module.ID, of p: consuming Program) {
    self.module = m
    self.program = p
    self.insertionContext = .init()
  }

  /// Returns the resources held by this instance.
  internal consuming func release() -> Program {
    self.program
  }

  /// Inserts the IR for the top-level declarations of `self.module`.
  internal mutating func incorporateTopLevelDeclarations() {
    for d in program[module].topLevelDeclarations {
      lower(d)
    }
  }

  /// Generates the definitions of synthesized functions.
  internal mutating func implementSynthesizedFunctions() {
    // TODO: Remove once the standard library compiles.
    if program[module].isStandardLibrary { return }

    for f in program[module].ir.functions.values.indices {
      guard case .synthesized(let d, let a) =  program[module].ir[f].name else { continue }

      // `f` is the implementation of a trait requirement. The first parameter of `f` witnesses the
      // conformance of the operation's receiver (i.e., `self` in sources) to the trait defining
      // the requirement whereas the receiver is the second operator.
      switch d {
      case program.standardLibraryDeclaration(.deinitializableDeinit):
        implementSynthesizedDeinitializer(f, deinitializing: .parameter(1), instantiatedWith: a)
      case program.standardLibraryDeclaration(.movableTakeValueSet):
        implementSynthesizedTakeValue(f, for: a)
      case program.standardLibraryDeclaration(.movableTakeValueInout):
        implementSynthesizedTakeValue(f, for: a)
      case program.standardLibraryDeclaration(.copyableCopy):
        implementSynthesizedCopy(f, for: a)
      default:
        continue // TODO
      }
    }
  }

  /// Generates the body of `f`, which is a synthetic implementation deinitializing `s`, whose type
  /// has been instantiated with `a`.
  ///
  /// The object to deinitialize is either a tuple or an instance of some struct or enum `T` bound
  /// to `s`, which is a parameter of `f`. In the latter case, the declaration of `T` is visible
  /// from `self.module` and, if it is generic, `a` contains the type arguments with which it has
  /// been instantiated.
  private mutating func implementSynthesizedDeinitializer(
    _ f: IRFunction.ID, deinitializing s: IRValue, instantiatedWith a: TypeArguments
  ) {
    // Nothing to do if the function has already been defined.
    if program[module].ir[f].isDefined { return }

    // Otherwise, generate an implementation.
    defining(f, at: program[module].ir[f].anchor) { (me) in
      me._emitDeinitializeMemberwise(s, instantiatedWith: a)
      me._return()
    }
  }

  /// Generates the body of `f`, which is a synthetic implementation moving an instance of a type
  /// that has been instantiated with `a`.
  ///
  /// `f` is a function with the following signature:
  ///
  ///     fun take_value(
  ///       let %p0: Movable<Self>, // witness of `Movable`
  ///       {set|inout} %p1: Self,  // target
  ///       sink %p2: Self,         // source
  ///       set %p3: Void
  ///     )
  ///
  /// The source is either a tuple or an instance of some struct or enum `T`. In the latter case,
  /// the declaration of `T` is visible from `self.module` and, if it is generic, `a` contains the
  /// type arguments with which it has been instantiated.
  private mutating func implementSynthesizedTakeValue(_ f: IRFunction.ID, for a: TypeArguments) {
    let ps = program[module].ir[f].signature.termParameters
    assert(ps.count == 4)
    assert(ps[1].type == ps[2].type, "source and destination types must equal")

    // Nothing to do if the function has already been defined.
    if program[module].ir[f].isDefined { return }

    defining(f, at: program[module].ir[f].anchor) { (me) in
      // `%p1` and `%p2` are typed by `Self`; cast them to the more specific type `t`, which
      // instructions emitted below expect as the type of their operands.
      let t = me.program.types.substitute(a, in: ps[1].type)
      let source = me._place_cast(.parameter(2), as: .sink, t)
      let target = me._place_cast(.parameter(1), as: ps[1].access, t)

      let (base, arguments) = me.program.types.seenAsBaseTypeApplication(t)
      switch me.program.types.tag(of: base) {
      case Struct.self:
        let r = me.program.types[me.program.types.castUnchecked(base, to: Struct.self)].declaration
        me._emitMoveParts(
          ps[1].access, source, to: target, instanceOf: r, instantiatedWith: arguments)
      case Tuple.self:
        let u = me.program.types.castUnchecked(base, to: Tuple.self)
        me._emitMoveParts(
          ps[1].access, .init(source, instanceOf: u), to: target)
      default:
        unimplemented(
          "synthetic implementation of 'Movable.take_value(:)' for '\(me.program.show(t))'")
      }

      me._assume_state(me.currentFunction.returnRegister!, initialized: true)
      me._return()
    }
  }

  /// Generates the body of `f`, which is a synthetic implementation copying an instance of a type
  /// that has been instantiated with `a`.
  ///
  /// `f` is a function with the following signature:
  ///
  ///     fun $synthesized[Copyable.copy for Self: X](
  ///       let %p0: Copy<Self>, // `Copyable` witness, containing a captured Movable<Self>.
  ///       let %p1: Self,       // source
  ///       set %p2: Self        // target
  ///     )
  ///
  /// The source is either a tuple or an instance of some struct or enum `T`. In the latter case,
  /// the declaration of `T` is visible from `self.module` and, if it is generic, `a` contains the
  /// type arguments with which it has been instantiated.
  private mutating func implementSynthesizedCopy(_ f: IRFunction.ID, for a: TypeArguments) {
    let ps = program[module].ir[f].signature.termParameters
    assert(ps.count == 3)
    assert(ps[1].type == ps[2].type, "source and destination types must equal")

    // Nothing to do if the function has already been defined.
    if program[module].ir[f].isDefined { return }

    defining(f, at: program[module].ir[f].anchor) { (me) in
      // `%p1` and `%p2` are typed by `Self`; cast them to the more specific type `t`, which
      // instructions emitted below expect as the type of their operands.
      let t = me.program.types.substitute(a, in: ps[1].type)
      let source = me._place_cast(.parameter(1), as: .let, t)
      let target = me._place_cast(.parameter(2), as: .set, t)

      let (base, arguments) = me.program.types.seenAsBaseTypeApplication(t)
      switch me.program.types.tag(of: base) {
      case Struct.self:
        let r = me.program.types[me.program.types.castUnchecked(base, to: Struct.self)].declaration
        me._emitCopyParts(source, to: target, instanceOf: r, instantiatedWith: arguments)
      case Tuple.self:
        let u = me.program.types.castUnchecked(base, to: Tuple.self)
        me._emitCopyParts(.init(source, instanceOf: u), to: target)
      default:
        unimplemented("synthetic implementation of 'Copyable.copy(:)' for '\(me.program.show(t))'")
      }

      me._return()
    }
  }

  /// Returns `true` iff `n` identifies a synthesized implementation of a trait requirement for a
  /// built-in tuple conformance.
  ///
  /// The result is `false` unless `n` is equal to `.synthesized(_, a)`, where `a` maps the `Self`
  /// parameter of a trait to a tuple.
  private func isBuiltinTupleConformanceImplementation(_ n: IRFunction.Name) -> Bool {
    if case .synthesized(_, let a) = n, let u = a.values.uniqueElement {
      return program.types.tag(of: u) == Tuple.self
    } else {
      return false
    }
  }

  /// Returns a witness of the conformance of `t` to `p` if the function being lowered implements a
  /// trait requirement for a built-in tuple conformance.
  ///
  /// The result is `nil` unless `self.currentFunction` is a synthesized implementation of a trait
  /// requirement for a built-in conformance and `t` is a type parameter of that implementation.
  private mutating func builtinTupleConformanceArgument(
    witnessing t: AnyTypeIdentity, is p: Program.StandardLibraryEntity
  ) -> IRValue? {
    guard
      isBuiltinTupleConformanceImplementation(currentFunction.name),
      let i = currentFunction.signature.typeParameters.firstIndex(where: { (p) in p == t })
    else { return nil }

    let w = program.typeOfWitness(of: t, is: .deinitializable)
    return _witness_table_capture(i, of: .parameter(0), as: w)
  }

  // MARK: Lowering

  /// Generates the IR of `d`.
  private mutating func lower(_ d: DeclarationIdentity) {
    switch program.tag(of: d) {
    case AssociatedTypeDeclaration.self:
      break
    case BindingDeclaration.self:
      lower(program.castUnchecked(d, to: BindingDeclaration.self))
    case ConformanceDeclaration.self:
      lower(program.castUnchecked(d, to: ConformanceDeclaration.self))
    case EnumCaseDeclaration.self:
      lower(program.castUnchecked(d, to: EnumCaseDeclaration.self))
    case EnumDeclaration.self:
      lower(program.castUnchecked(d, to: EnumDeclaration.self))
    case ExtensionDeclaration.self:
      lower(program.castUnchecked(d, to: ExtensionDeclaration.self))
    case FunctionBundleDeclaration.self:
      lower(program.castUnchecked(d, to: FunctionBundleDeclaration.self))
    case FunctionDeclaration.self:
      lower(program.castUnchecked(d, to: FunctionDeclaration.self))
    case ImportDeclaration.self:
      break
    case StructDeclaration.self:
      lower(program.castUnchecked(d, to: StructDeclaration.self))
    case TraitDeclaration.self:
      lower(program.castUnchecked(d, to: TraitDeclaration.self))
    case TypeAliasDeclaration.self:
      break
    case VariableDeclaration.self:
      break
    case TypeAliasDeclaration.self:
      break
    default:
      program.unexpected(d)
    }
  }

  /// Generates the IR of `d`.
  private mutating func lower(_ d: BindingDeclaration.ID) {
    // Local binings can be stored or projected.
    if program.isLocal(d) {
      if program[program[d].pattern].introducesStoredBindings {
        lower(storedBinding: d)
      } else {
        lower(remoteBinding: d)
      }
    }

    // Global bindings denote global constants computed lazily.
    else {
      lower(globalBinding: d)
    }
  }

  /// Generates the IR of `d`, which declares stored local bindings.
  private mutating func lower(storedBinding d: BindingDeclaration.ID) {
    let binder = program[d].pattern
    assert(program.isLocal(d))
    assert(program[binder].introducer.value == anyOf(.var, .sinklet))

    // Allocate storage for all the names declared by `d` in a single aggregate.
    let storage = lowering(d, { $0._alloca($0.program.type(assignedTo: d)) })
    let lhs = program[binder].pattern

    // Declare all names introduced by the binding, initializing them if possible.
    if let rhs = program[d].initializer {
      lowerInitialization(bindingsIn: lhs, storedIn: storage, consuming: rhs)
    } else {
      declareBindings(in: lhs, relativeTo: storage)
    }
  }

  /// Generates the IR of `d`, which declares remote local bindings.
  private mutating func lower(remoteBinding d: BindingDeclaration.ID) {
    let binder = program[d].pattern
    assert(program.isLocal(d))
    assert(program[binder].introducer.value == anyOf(.let, .set, .inout))

    // Is there an initializer?
    if let rhs = program[d].initializer {
      let request = AccessEffect(program[binder].introducer.value)
      let x0 = lowered(lvalue: rhs)
      let x1 = lowering(rhs, { (me) in  me._access([request], from: x0) })
      declareBindings(in: program[binder].pattern, relativeTo: x1)
    }

    // Otherwise report an error and introduce bindings as though they were uninitialized.
    else {
      let storage = lowering(d, { $0._alloca($0.program.type(assignedTo: d)) })
      declareBindings(in: program[binder].pattern, relativeTo: storage)
      report(program.missingBindingInitializer(d))
    }
  }

  /// Generates the IR of `d`, which declares remote local bindings.
  private mutating func lower(globalBinding d: BindingDeclaration.ID) {
    if let rhs = program[d].initializer {
      // Emit the definition of the global's initializer.
      let global = demandLoweredDeclaration(variable: d)
      let lhs = program[program[d].pattern].pattern
      let initializer = program[module].ir.identity(function: global.initializer.function!)!
      defining(initializer, at: program.anchor(introducerOf: d)) { (me) in
        me.lowerInitialization(bindingsIn: lhs, storedIn: .parameter(0), consuming: rhs)
        me.lowering(rhs, { $0._return() })
      }
    } else {
      report(program.missingBindingInitializer(d))
    }
  }

  /// Generates IR for initializing the bindings declared in `lhs`, which refer to parts of
  /// `storage`, by consuming `rhs`.
  private mutating func lowerInitialization(
    bindingsIn lhs: PatternIdentity, storedIn storage: IRValue,
    consuming rhs: ExpressionIdentity
  ) {
    visit(lhs, nextTo: rhs, at: []) { (me, l, r, i) in
      switch me.program.tag(of: l) {
      case TuplePattern.self, VariableDeclaration.self:
        let s = me.lowering(l, { $0._subfield(storage, at: i) })
        me.lower(store: r, to: s)
        me.declareBindings(in: l, relativeTo: s)

      case WildcardLiteral.self:
        let s = me.lowered(lvalue: r)
        me.lowering(l, { _ = $0._emitDeinitialize(s) })

      default:
        me.program.unexpected(l)
      }
    }
  }

  /// Declares the bindings that are introduced in `p` and whose storage is in `s`.
  private mutating func declareBindings(in p: PatternIdentity, relativeTo s: IRValue) {
    switch program.tag(of: p) {
    case VariableDeclaration.self:
      let d = program.castUnchecked(p, to: VariableDeclaration.self)
      associate(.init(d), with: s)

    case TuplePattern.self:
      let t = program.castUnchecked(p, to: TuplePattern.self)
      for (i, e) in program[t].elements.enumerated() {
        let x = lowering(e, { $0._subfield(s, at: [i]) })
        declareBindings(in: e, relativeTo: x)
      }

    case WildcardLiteral.self:
      break

    default:
      program.unexpected(p)
    }
  }

  /// Generates the IR of `d`.
  private mutating func lower(_ d: ConformanceDeclaration.ID) {
    // Lower explicit requirement implementations first.
    if let ms = program[d].members {
      for m in ms { lower(m) }
    }

    let conformance = demandLoweredDeclaration(functionOrConformance: .init(d))
    defining(conformance, at: program.anchor(introducerOf: d)) { (me) in
      me.lowerDefinition(d)
    }
  }

  /// Generates the IR of the subscript that projects the witness declared by `d`, assuming the
  /// insertion context is configured to generate IR into its lowered form.
  private mutating func lowerDefinition(_ d: ConformanceDeclaration.ID) {
    insertionContext.anchor = program.anchor(introducerOf: d)
    let (_, witness) = currentFunction.signature.output.remote!

    // If the conformance is a nested given, we can simply extract the witness from the parameter
    // accepting a witness of a conformance to the enclosing trait.
    if program.isRequirement(d) {
      let x0 = _implementation(.init(d), in: .parameter(0), as: witness)
      let x1 = _access([.let], from: x0)
      _yield(x1)
      _return()
      return
    }

    // Otherwise we must create and project a new witness table. For each function or subscript
    // requirement, we create an "interface" function that simply forwards its arguments to the
    // corresponding implementation, which was resolved during typing. We do not emit any IR for
    // the interface of synthetic implementations.

    let table = program.implementations(definedBy: d)
    let concept = program.types[table.concept].declaration
    let requirements = program.requirements(of: table.concept)
    unimplemented(if: !requirements.types.isEmpty, "associated types")

    var entries: [IRValue] = .init(minimumCapacity: requirements.all.count)
    let incompleteTable: () -> Never = { [s = program.spanForDiagnostic(about: d)] in
      fatalError("incomplete witness table at \(s)")
    }

    for r in requirements.conformances {
      let implementation = table.conformance(implementing: r) ?? incompleteTable()
      entries.append(_emit(witness: implementation))
    }

    for r in requirements.members {
      unimplemented(
        if: program.types.hasContext(program.type(assignedTo: r)),
        "generic trait requirement")

      // Declare the interface function.
      let implementation = table.member(implementing: r) ?? incompleteTable()
      let interface = demandLoweredDeclaration(
        implementationOf: r, synthesized: implementation.isSynthetic, for: d, table.arguments)

      // Add the interface to the witness table.
      entries.append(functionReference(to: interface))

      // Emit the definition of the interface function.
      switch implementation {
      case .synthetic(let m, _):
        // Nothing to do for synthetic implementations.
        assert(m == r)

      case .inherited(_, let m, true) where program.traitRequiring(m) == concept:
        // The implementation is defined in the trait itself.
        defineRequirementInterface(
          interface, adaptingDefaultImplementation: m, instantiatedWith: table.arguments, for: d)

      case .direct(let m):
        // The implementations is defined either in the conformance declaration directly or in the
        // declaration of the conforming type.
        defineRequirementInterface(
          interface, adaptingCustomImplementation: m, for: d, declaring: witness)

      default:
        // The implementations is inherited by a trait or extension.
        defineRequirementInterface(
          interface, adaptingInheritedImplementation: implementation, for: d)
      }
    }

    // Capture the conformance's term parameters in the witness table.
    var captures: [IRValue] = []
    for (i, p) in currentFunction.signature.termParameters.enumerated() {
      assert(p.access == .let, "unexpected `\(p.access)`-bound conformance parameter")
      captures.append(_access([.let], from: .parameter(i)))
    }

    // The witness table may be generic.
    let ts = TypeArguments.init(
      mapping: currentFunction.signature.typeParameters, to: \.erased)
    let x0 = _witness_table(
      instantiatedWith: ts, aggregating: entries, capturing: captures, as: witness)
    let x1 = _access([.let], from: x0)
    _yield(x1)
    _end(IRAccess.self, openedBy: x1)
    _return()
  }

  /// Defines the body of `interface`, which is an interface forwarding arguments to the default
  /// implementation of `m` instantiated with `ts` for the witness projected by `d`.
  ///
  /// `m` identifies a trait requirement with a default implementation. `interface` is the entry of
  /// the witness table corresponding to `m`.
  ///
  /// This method is called by `lowerDefinition(_:)` while lowering a conformance declaration, so
  /// that `self.currentFunction` refers to the lowered form of `d`. It emits IR in the body of
  /// `interface` that forwards the arguments of the conformance to `m`.
  private mutating func defineRequirementInterface(
    _ interface: IRFunction.ID,
    adaptingDefaultImplementation m: DeclarationIdentity,
    instantiatedWith ts: TypeArguments,
    for d: ConformanceDeclaration.ID
  ) {
    defining(interface, at: program.anchor(introducerOf: d)) { (me) in
      let defaultImplementation = me.demandLoweredDeclaration(functionOrConformance: m)
      let callee = me.functionReference(to: defaultImplementation)
      me._emitCallRequirementImplementation(callee, with: [.parameter(0)], instantiatedWith: ts)
    }
  }

  /// Defines the body of `interface`, which is an interface forwarding arguments to the entity `m`
  /// that implements a requirement for the witness of type `w` projected by `d`.
  ///
  /// `m` identifies an entity that is declared either in `d` or in the declaration of the type for
  /// which `d` declares a conformance. `interface` is the entry of the witness table corresponding
  /// to the requirement that `m` implements.
  ///
  /// This method is called by `lowerDefinition(_:)` while lowering a conformance declaration, so
  /// that `self.currentFunction` refers to the lowered form of `d`. It emits IR in the body of
  /// `interface` that forwards the arguments of the conformance to `m`. If `m` is declared in `d`,
  /// then those arguments include the captures of the witness table. The following to illustrate:
  ///
  ///     trait P { fun f(x: Int) }
  ///     trait Q { fun g(x: Int) }
  ///     given w: <T is P> => T is Q { fun g(x: Int) { self.f(x) } }
  ///
  /// Here, the witness of `T`s conformance to `P` becomes a term parameter of `w` whose value is
  /// captured by the witness table projected by `w`. This witness also becomes a term parameter of
  /// `g` because it is defined in the conformance. Hence, the requirement interface stored in the
  /// witness table table must extract the argument of this parameter from the table's captures.
  ///
  /// No capture is forwarded if `m` is declared outside of `d` since in that case the parameters
  /// of `d`'s lowered form do not also become parameters of `m`'s lowered form.
  private mutating func defineRequirementInterface(
    _ interface: IRFunction.ID,
    adaptingCustomImplementation m: DeclarationIdentity,
    for d: ConformanceDeclaration.ID, declaring w: AnyTypeIdentity
  ) {
    let ts = argumentsInstantiating(implementation: m, for: d, declaring: w)
    let cs = currentFunction.signature.termParameters
    defining(interface, at: program.anchor(introducerOf: d)) { (me) in
      me.associate(.init(d), with: .parameter(0))
      let result = me.currentFunction.returnRegister ?? .poison(.place(.error))
      let callee = me.loweredCallee(
        referringTo: m, boundTo: nil, appliedBy: nil,
        writingResultTo: result)
      var xs = callee.arguments

      // Forward the witness table's captures if necessary.
      if me.program.conformanceDeclaring(member: m) != nil {
        for (i, c) in cs.enumerated() {
          xs.append(me._witness_table_capture(i, of: .parameter(0), as: c.type))
        }
      }

      me._emitCallRequirementImplementation(callee.value, with: xs, instantiatedWith: ts)
    }
  }

  /// Defines the body of `interface`, which is an interface forwarding arguments to the entity `m`
  /// that implements a requirement for the witness projected by `d`.
  ///
  /// `m` identifies a member inherited by a trait or extension and implements a requirement of the
  /// conformance declared by `d`. `interface` is the entry of the witness table corresponding to
  /// the requirement that `m` implements.
  ///
  /// This method is called by `lowerDefinition(_:)` while lowering a conformance declaration, so
  /// that `self.currentFunction` refers to the lowered form of `d`. It emits IR in the body of
  /// `interface` that forwards the arguments of the conformance to `m`.
  private mutating func defineRequirementInterface(
    _ interface: IRFunction.ID,
    adaptingInheritedImplementation m: DeclarationReference,
    for d: ConformanceDeclaration.ID
  ) {
    defining(interface, at: program.anchor(introducerOf: d)) { (me) in
      me.associate(.init(d), with: .parameter(0))
      let result = me.currentFunction.returnRegister ?? .poison(.place(.error))
      let callee = me.loweredCallee(
        referringTo: m, qualifiedBy: nil, appliedBy: nil,
        writingResultTo: result, at: me.currentAnchor)
      me._emitCallRequirementImplementation(
        callee.value, with: callee.arguments, instantiatedWith: callee.typeArguments)
    }
  }

  /// Generates the IR of `d`.
  private mutating func lower(_ d: EnumCaseDeclaration.ID) {
    withClearContext({ (me) in me.lowerInClearContext(d) })
  }

  /// Generates the IR of `d` assuming the insertion context is clear.
  private mutating func lowerInClearContext(_ d: EnumCaseDeclaration.ID) {
    let f = demandLoweredDeclaration(constructor: d)
    assert(!program[module].ir[f].isDefined, "function already lowered")
  }

  /// Generates the IR of `d`.
  private mutating func lower(_ d: EnumDeclaration.ID) {
    for c in program[d].conformances {
      lower(c)
    }

    for m in program[d].members {
      if let b = program.cast(m, to: BindingDeclaration.self) {
        // We can assume the member is static, otherwise typer would have complained.
        lower(globalBinding: b)
      } else {
        lower(m)
      }
    }
  }

  /// Generates the IR of `d`.
  private mutating func lower(_ d: ExtensionDeclaration.ID) {
    for m in program[d].members {
      lower(m)
    }
  }

  /// Generates the IR of variants in `d`.
  private mutating func lower(_ d: FunctionBundleDeclaration.ID) {
    for m in program[d].variants {
      let f = demandLoweredDeclaration(functionOrConformance: .init(m))
      if let body = program[m].body {
        defining(f, at: program.anchor(introducerOf: m)) { (me) in
          me.lowerDefinition(body, of: m)
        }
      } else {
        assert(!program.requiresDefinition(.init(m)), "ill-formed syntax")
      }
    }
  }

  /// Generates the IR of `d`.
  private mutating func lower(_ d: FunctionDeclaration.ID) {
    let f = demandLoweredDeclaration(functionOrConformance: .init(d))
    if let body = program[d].body {
      defining(f, at: program.anchor(introducerOf: d)) { (me) in
        me.lowerDefinition(body, of: d)
      }
    } else {
      assert(!program.requiresDefinition(.init(d)), "ill-formed syntax")
    }
  }

  /// Generates the definition of `d`, which is a function or subscript whose body is `definition`,
  /// assuming the insertion context is configured to generate IR into the lowered form of `d`.
  private mutating func lowerDefinition<T: Declaration & Scope>(
    _ definition: [StatementIdentity], of d: T.ID
  ) {
    // Setup the function's parameters.
    for (i, p) in currentFunction.signature.termParameters.enumerated() {
      let v = IRValue.parameter(i)

      // Update the local bindings of the function.
      if let local = p.declaration {
        insertionContext.function!.associate(local, with: v)
      }

      // Assume `p` is initialized if it's a `set` parameter other than the return register
      // accessing the storage of a trivially initializable object (e.g., an empty struct).
      if (p.access == .set) && (v != currentFunction.returnRegister) {
        if program.isTriviallyInitializable(p.type, in: .init(node: d)) {
          _assume_state(v, initialized: true)
        }
      }
    }

    // If we're defining a default implementation in a trait, update the local bindings to map each
    // abstract given to a property access. Unused givens will be removed by dead code elimination.
    if let t = program.traitRequiring(d) {
      let ms = program.declarations(of: ConformanceDeclaration.self, lexicallyIn: .init(node: t))
      for m in ms {
        let w = program.type(assignedTo: m)
        let v = _implementation(.init(m), in: .parameter(0), as: w)
        insertionContext.function!.associate(.init(m), with: v)
      }
    }

    switch lower(statements: definition) {
    case .return(let r):
      lowering(r, { $0._return() })

    case .next:
      lowering(after: definition.last!, { (me) in
        // If the function returns `Void`, assume the return register is initialized to deal with
        // elided return statements.
        if me.currentFunction.isProcedure {
          let r = me.currentFunction.returnRegister!
          me._assume_state(r, initialized: true)
        }

        // Add a return statement to terminate the block.
        me._return()
      })

    case .loopControl:
      break
    }
  }

  /// Generates the IR of the members in `d`.
  private mutating func lower(_ d: StructDeclaration.ID) {
    for c in program[d].conformances {
      lower(c)
    }

    for m in program[d].members {
      if let b = program.cast(m, to: BindingDeclaration.self) {
        // Nothing to do for non-static binding declarations.
        if program.isStatic(b) { lower(globalBinding: b) }
      } else {
        lower(m)
      }
    }
  }

  /// Generates the IR of the members in `d`.
  ///
  /// Requirements with no default implementation have no IR.
  private mutating func lower(_ d: TraitDeclaration.ID) {
    for m in program[d].members {
      lower(m)
    }
  }

  /// Generates the IR each statement in `statements`.
  private mutating func lower(statements: [StatementIdentity]) -> ControlFlow {
    for i in statements.indices {
      switch lower(statements[i]) {
      case .next:
        // Just move to the next instruction.
        continue

      case let c:
        // The last statement transferred control flow; we can skip the remaining statements.
        if (i + 1) < statements.count {
          report(.warning, "code will never be executed", about: statements[i + 1])
        }
        return c
      }
    }

    return .next
  }

  /// Generates the IR of `s`.
  private mutating func lower(_ s: StatementIdentity) -> ControlFlow {
    switch program.tag(of: s) {
    case Assignment.self:
      return lower(program.castUnchecked(s, to: Assignment.self))
    case Block.self:
      return lower(program.castUnchecked(s, to: Block.self))
    case Discard.self:
      return lower(program.castUnchecked(s, to: Discard.self))
    case If.self:
      return lowerAsStatement(program.castUnchecked(s, to: If.self))
    case LoopControl.self:
      return lower(program.castUnchecked(s, to: LoopControl.self))
    case PatternMatch.self:
      return lower(program.castUnchecked(s, to: PatternMatch.self))
    case Return.self:
      return lower(program.castUnchecked(s, to: Return.self))
    case While.self:
      return lower(program.castUnchecked(s, to: While.self))
    case Yield.self:
      return lower(program.castUnchecked(s, to: Yield.self))
    default:
      break
    }

    // Is `s` also an expression?
    if let e = program.castToExpression(s) {
      let v = lowered(lvalue: e)
      lowering(s, { _ = $0._emitDeinitialize(v) })
      return .next
    }

    // Is `s` also a declaration?
    else if let d = program.castToDeclaration(s) {
      lower(d)
      return .next
    }

    // Ill-formed AST.
    else { program.unexpected(s) }
  }

  /// Generates the IR of `s`.
  private mutating func lower(_ s: Assignment.ID) -> ControlFlow {
    // The LHS should be marked for mutation.
    if !program.isMarkedForMutation(program[s].lhs) {
      report(program.assignmentNotMarkedMutating(s))
      return .next
    }

    // If the LHS does not occur in the RHS, we can build the RHS in place.
    let lhs = program.read(program[s].lhs.erased, \InoutExpression.lvalue) ?? program[s].lhs
    if let n = program.cast(lhs, to: NameExpression.self) {
      if case .direct(let d) = program.declaration(referredToBy: n) {
        if !program.occurs(referenceTo: d, in: program[s].rhs) {
          let target = lowered(lvalue: lhs)
          lower(store: program[s].rhs, to: target)
          return .next
        }
      }
    }

    // Otherwise, the right-hand side stored to a temporary and then moved to the LHS.
    let t = program.type(assignedTo: program[s].rhs)
    let r = lowering(program[s].rhs, { $0._alloca(t) })
    lower(store: program[s].rhs, to: r)
    let l = lowered(lvalue: program[s].lhs)
    lowering(program[s].rhs, { $0._emitMove([.inout, .set], r, to: l) })

    return .next
  }

  /// Generates the IR of `s`.
  private mutating func lower(_ s: Block.ID) -> ControlFlow {
    lower(statements: program[s].statements)
  }

  /// Generates the IR of `s`.
  private mutating func lower(_ s: Discard.ID) -> ControlFlow {
    let v = lowered(lvalue: program[s].value)
    lowering(program[s].value, { _ = $0._emitDeinitialize(v) })
    return .next
  }

  /// Generates the IR of `s` lowered as a statement.
  @discardableResult
  private mutating func lowerAsStatement(_ s: If.ID) -> ControlFlow {
    let onFailure = insertionContext.function!.addBlock()
    let after = insertionContext.function!.addBlock()

    // Lower the conditions.
    for c in program[s].conditions {
      insertionContext.point = .end(of: lowerCondition(c, onFailure: onFailure))
    }

    // Lower the success branch.
    lowerAsBranch(StatementIdentity(program[s].success), joiningInto: after)

    // Lower the failure branch.
    insertionContext.point = .end(of: onFailure)
    lowerAsBranch(StatementIdentity(uncheckedFrom: program[s].failure.erased), joiningInto: after)

    // If neither branch returns control-flow (e.g., both branches return), then the "after" block
    // won't have any predecessor and will be removed during dead code elimination.
    insertionContext.point = .end(of: after)
    return .next
  }

  /// Generates the IR of `s`, which is a branch of a conditional statement whose control flow
  /// joins into `after`.
  private mutating func lowerAsBranch(_ s: StatementIdentity, joiningInto after: IRBlock.ID) {
    switch lower(s) {
    case .next:
      lowering(after: s, { $0._br(after) })
    case .return(let r):
      lowering(r, { $0._return() })
    case .loopControl:
      break
    }
  }

  /// Generates the IR of `s`.
  private mutating func lower(_ s: LoopControl.ID) -> ControlFlow {
    if let loop = insertionContext.innermostLoop {
      switch program[s].action {
      case .break:
        lowering(s) { $0._br(loop.exit) }
      case .continue:
        lowering(s) { $0._br(loop.head) }
      }
    } else {
      report(program.illegalLoopControl(s))
    }

    return .loopControl
  }

  /// Implements `lower(store:to:)` for match expressions.
  private mutating func lower(_ s: PatternMatch.ID) -> ControlFlow {
    let beforeJumpingToFirst = insertionContext.point!
    let after = _addBlock()
    let first = _addBlock()

    insertionContext.point = .end(of: first)
    let scrutinee = lowered(lvalue: program[s].scrutinee)
    var witnesses: [AnyTypeIdentity: IRValue] = [:]

    for b in program[s].branches {
      let onFailure = _addBlock()
      let onSuccess = lowering(program[b].pattern) { (me) in
        me._emitMatch(
          pattern: me.program[b].pattern, scrutinee: scrutinee, onFailure: onFailure,
          emittingWitnesses: beforeJumpingToFirst, reusing: &witnesses)
      }

      if let s = onSuccess {
        insertionContext.point = .end(of: s)
        lowerAsBranch(StatementIdentity(program[b].body), joiningInto: after)
      }
      insertionContext.point = .end(of: onFailure)
    }

    lowering(s) { (me) in
      me._emitTrap()
      me.insertionContext.point = beforeJumpingToFirst
      me._br(first)
    }

    insertionContext.point = .end(of: after)
    return .next
  }

  /// Generates the IR of `s`.
  private mutating func lower(_ s: Return.ID) -> ControlFlow {
    let r = currentFunction.returnRegister!

    // Store the return value into the return register.
    if let e = program[s].value {
      lower(store: e, to: r)
    } else if currentFunction.result(of: r)?.type == .void {
      lowering(s, { $0._assume_state(r, initialized: true) })
    }

    // The return instruction is emitted by the caller handling this control-flow effect.
    return .return(s)
  }

  /// Generates the IR of `s`.
  private mutating func lower(_ s: While.ID) -> ControlFlow {
    let head = _addBlock()
    let exit = _addBlock()

    lowering(at: program[s].introducer.site, in: program.parent(containing: s)) { (me) in
      me._br(head)
    }

    insertionContext.point = .end(of: head)
    for c in program[s].conditions {
      insertionContext.point = .end(of: lowerCondition(c, onFailure: exit))
    }

    var outer: LoopLabels? = LoopLabels(head: head, exit: exit)
    swap(&outer, &insertionContext.innermostLoop)
    defer { swap(&outer, &insertionContext.innermostLoop) }

    switch lower(program[s].body) {
    case .next:
      lowering(after: program[s].body, { $0._br(head) })
    case .return(let r):
      lowering(r, { $0._return() })
    case .loopControl:
      break
    }

    insertionContext.point = .end(of: exit)
    return .next
  }

  /// Generates the IR of `s`.
  private mutating func lower(_ s: Yield.ID) -> ControlFlow {
    let (k, _) = currentFunction.signature.output.remote!
    let v = lowered(lvalue: program[s].value)
    lowering(s) { (me) in
      let x = me._access([k], from: v)
      me._yield(x)
    }
    return .next
  }

  /// Generates IR for storing the value of `e` to `target`.
  ///
  /// `target` is an uninitialized place capable of holding the value denoted by `e` without any
  /// conversion (e.g., the result of an `alloca`). A `set` access is formed on that place before
  /// the value is stored.
  private mutating func lower(store e: ExpressionIdentity, to target: IRValue) {
    switch program.tag(of: e) {
    case BooleanLiteral.self:
      lower(store: program.castUnchecked(e, to: BooleanLiteral.self), to: target)
    case Call.self:
      lower(store: program.castUnchecked(e, to: Call.self), to: target)
    case Conversion.self:
      lower(store: program.castUnchecked(e, to: Conversion.self), to: target)
    case If.self:
      lower(store: program.castUnchecked(e, to: If.self), to: target)
    case InoutExpression.self:
      lower(store: program.castUnchecked(e, to: InoutExpression.self), to: target)
    case NameExpression.self:
      lower(store: program.castUnchecked(e, to: NameExpression.self), to: target)
    case StaticCall.self:
      lower(store: program.castUnchecked(e, to: StaticCall.self), to: target)
    case SyntheticExpression.self:
      lower(store: program.castUnchecked(e, to: SyntheticExpression.self), to: target)
    case TupleLiteral.self:
      lower(store: program.castUnchecked(e, to: TupleLiteral.self), to: target)
    case TupleMember.self:
      lower(store: program.castUnchecked(e, to: TupleMember.self), to: target)
    default:
      program.unexpected(e)
    }
  }

  /// Implements `lower(store:to:)` for Boolean literals.
  private mutating func lower(store e: BooleanLiteral.ID, to target: IRValue) {
    let v = IRValue.integer(
      program[e].value ? 1 : 0,
      program.types.demand(MachineType.i(1)))
    lowering(e) { (me) in
      let x0 = me._subfield(target, at: [0])
      me._emitInitialize(x0, with: v)
    }
  }

  /// Implements `lower(store:to:)` for call expressions.
  private mutating func lower(store e: Call.ID, to target: IRValue) {
    // Are we lowering a built-in scalar literal conversion?
    if let f = program.asBuiltinScalarLiteralConversion(program[e].callee) {
      let scalar = loweredBuiltinScalarLiteralConversion(e, applying: f)
      return lowering(e) { (me) in
        let x0 = me._subfield(target, at: [0])
        me._emitInitialize(x0, with: scalar)
      }
    }

    // Are we lowering a built-in call?
    else if let f = program.asBuiltinFunction(program[e].callee) {
      // `Builtin.assume_[un]initialized` is lowered directly to `assume_state`.
      if case .assumeInitialized(let s) = f {
        let x0 = lowered(lvalue: program[e].arguments.uniqueElement!.value)
        lowering(e) { (me) in
          me._assume_state(x0, initialized: s)
          me._assume_state(target, initialized: true)
        }
      } else {
        let t = program.dealiasedType(assignedTo: program[e].callee, assuming: Arrow.self)
        lowering(e) { (me) in
          let x0 = me._emitApply(builtin: f, ofType: t, to: me.program[e].arguments)
          me._emitInitialize(target, with: x0)
        }
      }
    }

    // Are we lowering a memberwise initialization?
    else if program.isMemberwiseInitializerReference(program[e].callee) {
      lower(memberwiseInitialization: e, of: target)
    }

    // Are we lowering a subscript application?
    else if program[e].style == .bracketed {
      let y = lower(call: e, output: .poison(.place(.error)))
      lowering(e, { $0._emitMove([.inout, .set], y, to: target) })
    }

    // Otherwise lower a function call.
    else {
      lower(call: e, output: target)
    }
  }

  /// Generates IR for initializing `target` in place with the arguments of `e`, which is the
  /// application of a memberwise initializer.
  private mutating func lower(memberwiseInitialization e: Call.ID, of target: IRValue) {
    // Memberwise initializers are for structs.
    let t = currentFunction.type(of: target)
    let s = program.cast(program.declaration(of: t)!, to: StructDeclaration.self)!

    // Construct each property in place.
    var i = 0
    program.forEachStoredProperty(of: s) { (v, p) in
      let a = program[e].arguments[i].value
      let x = lowering(a, { $0._subfield(target, at: p) })
      lower(store: a, to: x)
      i += 1
    }
    assert(i == program[e].arguments.count)

    // Mark the value initialized if it has no property.
    if i == 0 {
      lowering(e, { $0._assume_state(target, initialized: true) })
    }
  }

  /// Implements `lower(store:to:)` for conversion expressions.
  private mutating func lower(store e: Conversion.ID, to target: IRValue) {
    switch program[e].semantics.value {
    case .pointer:
      let x0 = lowered(lvalue: e)
      lowering(e) { (me) in
        me._emitMove([.inout, .set], x0, to: target)
      }

    default:
      let lhs = program.type(assignedTo: program[e].source)
      let rhs = program.type(assignedTo: e)

      // Trivial if the conversion does not involve any change of representation.
      if let s = program.types.unifiable(lhs, rhs) {
        assert(s.isEmpty)
        lower(store: program[e].source, to: target)
      } else {
        unimplemented(program.format("conversion from '%T' to '%T'", [lhs, rhs]))
      }
    }
  }

  /// Implements `lower(store:to:)` for conditional expressions.
  private mutating func lower(store e: If.ID, to target: IRValue) {
    let onFailure = insertionContext.function!.addBlock()
    let tail = insertionContext.function!.addBlock()

    // Typer should have guaranteed that the expression is single-expression bodied.
    let (e0, e1) = program.branches(of: e)!
    for c in program[e].conditions {
      insertionContext.point = .end(of: lowerCondition(c, onFailure: onFailure))
    }
    lower(store: e0, to: target)
    lowering(after: e0, { $0._br(tail) })

    insertionContext.point = .end(of: onFailure)
    lower(store: e1, to: target)
    lowering(after: e1, { $0._br(tail) })

    insertionContext.point = .end(of: tail)
  }

  /// Generates IR for using `n` as a condition of a test jumping to `onFailure` if the condition
  /// does not hold or the return value if it does.
  private mutating func lowerCondition(
    _ n: ConditionIdentity, onFailure: IRBlock.ID
  ) -> IRBlock.ID {
    let onSuccess = insertionContext.function!.addBlock()

    // Is the condition a simple Boolean expression?
    if let e = program.castToExpression(n) {
      let w = lowered(lvalue: e)
      lowering(e) { (me) in
        let b = me._loadWrappedBuiltin(w)
        me._condbr(b, onSuccess, onFailure)
      }
      insertionContext.point = .end(of: onSuccess)
    }

    // Is the condition applying pattern matching?
    else if program.tag(of: n) == BindingDeclaration.self {
      fatalError("not implemented")
    }

    // Something's wrong.
    else {
      program.unexpected(n)
    }

    return onSuccess
  }

  /// Implements `lower(store:to:)` for integer literals.
  private mutating func lower(store e: InoutExpression.ID, to target: IRValue) {
    let m = "'&' may only be used to assign a variable, form a binding, or pass an argument"
    report(.init(.error, m, at: program[e].marker.site))
  }

  /// Implements `lower(store:to:)` for name expressions.
  private mutating func lower(store e: NameExpression.ID, to target: IRValue) {
    if let d = program.asConstantCase(e) {
      lowering(e, { $0._emitInitialize(target, withConstantCase: d) })
    } else {
      let v = lowered(lvalue: e)
      lowering(e, { $0._emitMove([.inout, .set], v, to: target) })
    }
  }

  /// Implements `lower(store:to:)` for static calls.
  private mutating func lower(store e: StaticCall.ID, to target: IRValue) {
    let v = lowered(lvalue: e)
    lowering(e, { $0._emitMove([.inout, .set], v, to: target) })
  }

  /// Implements `lower(store:to:)` for synthetic expressions.
  private mutating func lower(store e: SyntheticExpression.ID, to target: IRValue) {
    lowering(e) { (me) in
      let v = me._emit(witness: me.program[e].value)
      me._emitMove([.inout, .set], v, to: target)
    }
  }

  /// Implements `lower(store:to:)` for tuple literals.
  private mutating func lower(store e: TupleLiteral.ID, to target: IRValue) {
    // Just mark the storage initialized if the literal is empty.
    if program[e].elements.isEmpty {
      lowering(e, { $0._assume_state(target, initialized: true) })
      return
    }

    // Otherwise, store each element in place.
    for (i, x) in program[e].elements.enumerated() {
      let s = lowering(x, { $0._subfield(target, at: [i]) })
      lower(store: x, to: s)
    }
  }

  /// Implements `lower(store:to:)` for tuple member selections.
  private mutating func lower(store e: TupleMember.ID, to target: IRValue) {
    let v = lowered(lvalue: e)
    lowering(e, { $0._emitMove([.inout, .set], v, to: target) })
  }

  /// The notional value of a lowered callee as a possibly partially applied IR function together
  /// with the place in which its result is written.
  private struct LoweredCallee {

    /// The IR values in the representation of `self.`
    private let operands: [IRValue]

    /// The value to which the callee is bound, if any.
    let receiver: IRValue?

    /// The type arguments notionally applied to the callee.
    let typeArguments: TypeArguments

    /// Creates an instance with the given properties.
    private init(operands: [IRValue], receiver: IRValue?, typeArguments: TypeArguments) {
      self.operands = operands
      self.receiver = receiver
      self.typeArguments = typeArguments
    }

    /// Creates an instance representing a use of `value`.
    ///
    /// - Parameters:
    ///   - typeArguments Type arguments partially instantiating the callee.
    ///   - usings Term arguments passed to the callee's contextual term parameters.
    ///   - receiver The value to which the callee is bound, if any.
    ///   - result The argument to the callee's output parameter if it is an ordinary function.
    init(
      _ value: IRValue,
      instantiatedWith typeArguments: TypeArguments = [:],
      appliedTo usings: [IRValue] = [],
      boundTo receiver: IRValue? = nil,
      writingResultTo result: IRValue
    ) {
      var vs: [IRValue] = .init(minimumCapacity: usings.underestimatedCount + 2)
      vs.append(value)
      vs.append(result)
      vs.append(contentsOf: usings)

      self.operands = vs
      self.receiver = receiver
      self.typeArguments = typeArguments
    }

    /// The lowered value of the callee (e.g., a function pointer).
    var value: IRValue {
      operands[0]
    }

    /// The place in which the result of the call is written iff `value` is not a subscript.
    var result: IRValue {
      operands[1]
    }

    /// The arguments passed to the callee's contextual term parameters.
    var usings: ArraySlice<IRValue> {
      operands[2...]
    }

    /// The term arguments notionally applied to the callee.
    ///
    /// This property includes the using parameters passed to `value` and, if `value` is a bound
    /// member, the receiver of that member.
    var arguments: Array<IRValue> {
      var xs = Array(operands[2...])
      if let r = receiver { xs.append(r) }
      return xs
    }

    /// Returns `self` notionally applied to `a`.
    ///
    /// `a` is appended to the term arguments of `self`. The result denotes a function partially
    /// applied to `a` and possibly expecting more arguments.
    consuming func applied(to a: IRValue) -> LoweredCallee {
      .init(operands: operands.appending(a), receiver: receiver, typeArguments: typeArguments)
    }

    /// Returns `self` notionally applied to `a`.
    ///
    /// `a` is appended to the type arguments of `self`. The result denotes a function partially
    /// applied to `a` and possibly expecting more arguments.
    ///
    /// - Requires: `self.typeArguments` is disjoint from `a`.
    consuming func instantiated(with a: TypeArguments) -> LoweredCallee {
      let ts = typeArguments.extended(with: a)
      return .init(operands: operands, receiver: receiver, typeArguments: ts)
    }

    /// Returns `self` notionally applied to `a`.
    ///
    /// `a` is appended to the type arguments of `self`. The result denotes a function partially
    /// applied to `a` and possibly expecting more arguments.
    ///
    /// - Requires: `self.typeArguments` is disjoint from `a`.
    consuming func instantiated<S: Sequence<(GenericParameter.ID, AnyTypeIdentity)>>(
      with a: S
    ) -> LoweredCallee {
      let ts = typeArguments.extended(with: a)
      return .init(operands: operands, receiver: receiver, typeArguments: ts)
    }

  }

  /// Generates IR for using `e` as the callee of `c` or a synthesized call.
  ///
  /// Let `f` be the result of this method. `f.value` is the IR function implementing the callee
  /// expressed by `e`. This function may be partially applied if `e` is a bound member and/or if
  /// it involves implicit arguments, in which case `f.arguments` contain these arguments.
  ///
  /// If `e` denotes an ordinary function, then `r` is the place in which the result of the call is
  /// written (i.e., the target of `lower(store:to:)`) and `f.result` is assigned to `r` unless `e`
  /// is a new expression. In this case, `r` is added to `f.arguments` and `f.result` is assigned
  /// to a fresh alloca.
  ///
  /// If `e` denotes a subscript, then `f.result` is assigned to a poison value.
  private mutating func loweredCallee(
    _ e: ExpressionIdentity, appliedBy c: Call.ID?, writingResultTo r: IRValue
  ) -> LoweredCallee {
    switch program.tag(of: e) {
    case InoutExpression.self:
      let f = program.castUnchecked(e, to: InoutExpression.self)
      return loweredCallee(program[f].lvalue, appliedBy: c, writingResultTo: r)

    case NameExpression.self:
      let f = program.castUnchecked(e, to: NameExpression.self)
      return loweredCallee(f, appliedBy: c, writingResultTo: r)

    case New.self:
      let f = program.castUnchecked(e, to: New.self)
      return loweredCallee(f, appliedBy: c, writingResultTo: r)

    case StaticCall.self:
      let f = program.castUnchecked(e, to: StaticCall.self)
      return loweredCallee(f, appliedBy: c, writingResultTo: r)

    case SyntheticExpression.self:
      let f = program.castUnchecked(e, to: SyntheticExpression.self)
      return loweredCallee(f, writingResultTo: r)

    default:
      program.unexpected(e)
    }
  }

  /// Generates IR for using `e` as the callee of `c` or a synthesized call.
  private mutating func loweredCallee(
    _ e: NameExpression.ID, appliedBy c: Call.ID?, writingResultTo r: IRValue
  ) -> LoweredCallee {
    loweredCallee(
      referringTo: program.declaration(referredToBy: e),
      qualifiedBy: program[e].qualification,
      appliedBy: c,
      writingResultTo: r,
      at: program.anchorForDiagnostics(about: e))
  }

  /// Generates IR for using `d` as a callee, possibly qualified by `qualification`, and occurring
  /// as the function applied by `c` or a synthesized call.
  ///
  /// This method implements the logic of `loweredCallee(_:appliedBy:writingResultTo:)` handling
  /// uses of a declaration expressed explicitly in sources or synthesized during compilation.
  private mutating func loweredCallee(
    referringTo d: DeclarationReference,
    qualifiedBy qualification: ExpressionIdentity?,
    appliedBy c: Call.ID?,
    writingResultTo r: IRValue,
    at anchor: Anchor
  ) -> LoweredCallee {
    switch d {
    case .builtin:
      // Calls to built-in functions should be handled elsewhere.
      fatalError("cannot create reference to built-in function")

    case .direct(let d):
      // The callee refers to a function directly.
      let f = loweredCallee(referringTo: d, boundTo: nil, appliedBy: c, writingResultTo: r)
      if let q = qualification {
        return f.instantiated(with: argumentsFromQualification(q, instantiating: f.value))
      } else {
        return f
      }

    case .member(let d):
      // The callee refers to a bound member.
      let receiver = lowered(lvalue: qualification!)
      let f = loweredCallee(referringTo: d, boundTo: receiver, appliedBy: c, writingResultTo: r)

      // If the reference is bound to a generic type, its type arguments have to be extracted from
      // the receiver's expression.
      let output = currentFunction.type(of: receiver)
      if let ts = program.types.select(output, \TypeApplication.arguments) {
        return f.instantiated(with: ts)
      } else {
        return f
      }

    case .inherited(let w, let m, let statically):
      // The callee refers to a member declared in extension.
      let receiver = statically ? nil : lowered(lvalue: qualification!)

      // Is the member declared in an extension?
      if let parent = program.extensionContaining(m) {
        let target = loweredCallee(
          referringTo: m, boundTo: receiver, appliedBy: c, writingResultTo: r)

        return lowering(at: anchor) { (me) in
          // References to members in extensions are expressed using a witness representing the
          // type and term arguments passed to parameters introduced by the extension.
          let (e, ts, xs) = me._emit(decompose: w)
          assert(e.value == .reference(.init(parent)))

          // We don't use `LoweredCallee.applied(to:)` because the type and using parameters of the
          // extension, which were read from the witness, occur before those of the target, which
          // where extracted from the callee's expression.
          return LoweredCallee(
            target.value,
            instantiatedWith: ts.extended(with: target.typeArguments),
            appliedTo: xs + target.usings,
            boundTo: target.receiver,
            writingResultTo: target.result)
        }
      }

      // The member is declared in a type or conformance declaration and it implements a trait
      // requirement for a conformance declaration.
      else {
        let interface = program.withTyper(typing: module) { (tp) in
          tp.typeOfInterface(presenting: m)
        }
        return lowering(at: anchor) { (me) in
          let x0 = me._emit(witness: w)
          let x1 = me._implementation(m, in: x0, as: interface)
          return LoweredCallee(x1, appliedTo: [x0], boundTo: receiver, writingResultTo: r)
        }
      }

    case .synthetic:
      unreachable("cannot generate callee from a reference to a synthetic definition")
    }
  }

  /// Generates IR using `d` as a callee, possibly bound to `receiver`, and occurring as the
  /// function applied by `c` or a synthesized call.
  ///
  /// This method implements the logic of `loweredCallee(_:appliedBy:writingResultTo:)` handling
  /// uses of `d` expressed explicitly in sources or synthesized during compilation.
  private mutating func loweredCallee(
    referringTo d: DeclarationIdentity,
    boundTo receiver: IRValue?,
    appliedBy c: Call.ID?,
    writingResultTo r: IRValue
  ) -> LoweredCallee {
    switch program.tag(of: d) {
    case EnumCaseDeclaration.self:
      let f = demandLoweredDeclaration(
        constructor: program.castUnchecked(d, to: EnumCaseDeclaration.self))
      return loweredCallee(referringTo: f, boundTo: receiver, writingResultTo: r)

    case FunctionDeclaration.self, VariantDeclaration.self:
      let f = demandLoweredDeclaration(functionOrConformance: d)
      return loweredCallee(referringTo: f, boundTo: receiver, writingResultTo: r)

    case FunctionBundleDeclaration.self:
      let b = program.castUnchecked(d, to: FunctionBundleDeclaration.self)
      return loweredCallee(referringTo: b, boundTo: receiver, appliedBy: c, writingResultTo: r)

    default:
      program.unexpected(d)
    }
  }

  /// Generates IR for using `f` as a callee that is optionally bound to `receiver`.
  ///
  /// This method implements the logic of `loweredCallee(_:appliedBy:writingResultTo:)` handling
  /// uses of `f` expressed explicitly in sources or synthesized during compilation.
  private mutating func loweredCallee(
    referringTo f: IRFunction.ID,
    boundTo receiver: IRValue?,
    writingResultTo r: IRValue
  ) -> LoweredCallee {
    LoweredCallee(functionReference(to: f), boundTo: receiver, writingResultTo: r)
  }

  /// Generates IR for using `f` as a callee that is optionally bound to `receiver`.
  ///
  /// This method implements the logic of `loweredCallee(_:appliedBy:writingResultTo:)` handling
  /// uses of `f` expressed explicitly in sources or synthesized during compilation.
  private mutating func loweredCallee(
    referringTo f: FunctionBundleDeclaration.ID,
    boundTo receiver: IRValue?,
    appliedBy c: Call.ID?,
    writingResultTo r: IRValue
  ) -> LoweredCallee {
    let usedMutably = c.map({ (e) in program.isUsedMutably(calleeOf: e) }) ?? false
    let candidates = program.effects(f).intersection(usedMutably ? .inplace : .functional)

    // Is there a unique variant applicable?
    if let k = candidates.uniqueElement {
      let v = program.variant(k, of: f)!
      let f = demandLoweredDeclaration(functionOrConformance: .init(v))
      return loweredCallee(referringTo: f, boundTo: receiver, writingResultTo: r)
    }

    // Otherwise, construct a bundle reference that will be reified later.
    else {
      let s = prototype(function: .init(f), usedMutably: usedMutably)
      let t = program.types.demand(s)
      let v = IRValue.bundle(f, t, candidates)
      return LoweredCallee(v, boundTo: receiver, writingResultTo: r)
    }
  }

  /// Generates IR for using `e` as the callee of `c` or a synthesized call.
  private mutating func loweredCallee(
    _ e: New.ID, appliedBy c: Call.ID?, writingResultTo r: IRValue
  ) -> LoweredCallee {
    // When the callee is a new expression (e.g., `T.new(x)`), the `result` is passed as the `self`
    // argument of the underlying initializer. The return type of the initializer is a unit value.
    let x = lowering(e, { (me) in me._alloca(.void) })
    let f = loweredCallee(program[e].target, appliedBy: c, writingResultTo: r)

    // The qualification may define type arguments.
    let ts = argumentsFromQualification(program[e].qualification, instantiating: f.value)
    return LoweredCallee(
      f.value, instantiatedWith: f.typeArguments.extended(with: ts),
      appliedTo: Array(f.usings), boundTo: f.result, writingResultTo: x)
  }

  /// Generates IR for using `e` as the callee of `c` or a synthesized call.
  private mutating func loweredCallee(
    _ e: StaticCall.ID, appliedBy c: Call.ID?, writingResultTo r: IRValue
  ) -> LoweredCallee {
    let poly = loweredCallee(program[e].callee, appliedBy: c, writingResultTo: r)

    // Gather the type parameters of the callee; there should be as many as arguments.
    let (context, _) = program.types.contextAndHead(currentFunction.type(of: poly.value))

    // Construct a mapping from type parameter to its argument.
    let ps = context.parameters.dropFirst(poly.typeArguments.count)
    let ts = zip(ps, program[e].arguments).map { (p, a) in
      let t = program.dealiasedType(assignedTo: a, assuming: Metatype.self)
      return (p, program.types[t].inhabitant)
    }

    let mono = poly.instantiated(with: ts)
    assert(
      context.parameters.elementsEqual(mono.typeArguments.parameters),
      "invalid type arguments")
    return mono
  }

  /// Generates IR for using `e` as the callee of `c` or a synthesized call.
  private mutating func loweredCallee(
    _ e: SyntheticExpression.ID, writingResultTo r: IRValue
  ) -> LoweredCallee {
    loweredCallee(
      program[e].value,
      output: r,
      at: program[e].site,
      in: program.parent(containing: e))
  }

  /// Generates IR for using `e` as a callee, anchoring new instructions at `site` and `scope`.
  ///
  /// This method implements the logic of `loweredCallee(_:appliedBy:writingResultTo:)` handling
  /// uses of a witness expression.
  private mutating func loweredCallee(
    _ e: WitnessExpression, output result: IRValue, at site: SourceSpan, in scope: ScopeIdentity
  ) -> LoweredCallee {
    switch e.value {
    case .identity(let e):
      return loweredCallee(e, appliedBy: nil, writingResultTo: result)

    case .termApplication(let f, let a):
      let x = loweredCallee(f, output: result, at: site, in: scope)
      let y = lowering(at: site, in: scope, { (me) in me._emit(witness: a) })
      return x.applied(to: y)

    case .typeApplication(let f, let a):
      let poly = loweredCallee(f, output: result, at: site, in: scope)
      return poly.instantiated(with: a)

    default:
      fatalError("not implemented")
    }
  }

  /// Generates IR for lowering the given function or subscript call.
  ///
  /// The callee of `e` is the expression of a function or subscript other than a built-in function
  /// or scalar conversion. If `e` is an ordinary function call, `target` is the place in which the
  /// result of the call is written. Otherwise, it is a poison value.
  ///
  /// - Returns: a place holding the result of the call: for a function call, the place into which
  ///   the callee writes its result; for a subscript call, the resulting projection.
  @discardableResult
  private mutating func lower(call e: Call.ID, output target: IRValue) -> IRValue {
    // Compute the value of the callee, which may be a function or subscript.
    let f = loweredCallee(program[e].callee, appliedBy: e, writingResultTo: target)
    let callee = f.typeArguments.isEmpty
      ? f.value : lowering(program[e].callee, { $0._type_apply(f.value, to: f.typeArguments) })

    // There's at least one operand per argument, more if the callee accepts using parameters.
    var arguments = f.arguments
    arguments.reserveCapacity(arguments.count + program[e].arguments.count)

    // We compute lvalues first and query accesses next, so that mutable accesses passed down to
    // the call are not formed prematurely. This behavior supports calls to mutating methods in
    // which arguments involve (but do not retain) the receiver (e.g., `&x.modify(x.read())`).
    for a in program[e].arguments {
      arguments.append(lowered(lvalue: a.value))
    }

    return lowering(e) { (me) in
      // Form accesses on the parameters right before the call. Note that we won't close these
      // accesses here because, if the callee is a subscript, then the lifetimes of the parameters'
      // accesses have to cover all uses of the projected value, which are not known yet. We'll
      // delay the work until lifetime analysis instead.
      if me.program[e].style == .parenthesized {
        me._apply(callee, arguments, into: f.result, argumentAccesses: .form)
        return f.result
      } else {
        return me._project(callee, arguments, afterFormingAccesses: true)
      }
    }
  }

  /// Generates IR for computing the place of the value denoted by `e`.
  ///
  /// The return value is a place holding the value of `e`. If `e` computes a rvalue, this value is
  /// moved into a new stack allocation.
  private mutating func lowered(lvalue e: ExpressionIdentity) -> IRValue {
    switch program.tag(of: e) {
    case Call.self:
      return lowered(lvalue: program.castUnchecked(e, to: Call.self))
    case Conversion.self:
      return lowered(lvalue: program.castUnchecked(e, to: Conversion.self))
    case InoutExpression.self:
      return lowered(lvalue: program.castUnchecked(e, to: InoutExpression.self))
    case NameExpression.self:
      return lowered(lvalue: program.castUnchecked(e, to: NameExpression.self))
    case StaticCall.self:
      return lowered(lvalue: program.castUnchecked(e, to: StaticCall.self))
    case TupleMember.self:
      return lowered(lvalue: program.castUnchecked(e, to: TupleMember.self))
    default:
      return loweredAsTemporary(e)
    }
  }

  /// Generates IR for storing the value of `e` in a new place allocated on the stack.
  private mutating func loweredAsTemporary(_ e: ExpressionIdentity) -> IRValue {
    let t = program.type(assignedTo: e)
    let s = lowering(e) { $0._alloca(t) }
    lower(store: e, to: s)
    return s
  }

  /// Implements `lower(lvalue:)` for call expressions.
  private mutating func lowered(lvalue e: Call.ID) -> IRValue {
    if program[e].style == .parenthesized {
      return loweredAsTemporary(.init(e))
    } else {
      return lower(call: e, output: .poison(.place(.error)))
    }
  }

  /// Implements `lower(lvalue:)` for explicit conversions.
  private mutating func lowered(lvalue e: Conversion.ID) -> IRValue {
    switch program[e].semantics.value {
    case .pointer:
      // The right-hand side is a remote type.
      let t = program.dealiasedType(assignedTo: program[e].target, assuming: Metatype.self)
      let u = program.types.cast(program.types[t].inhabitant, to: RemoteType.self)!
      let k = program.types[u].access

      let x0 = lowered(lvalue: program[e].source)
      return lowering(e) { (me) in
        let x1 = me._load(x0)
        return me._pointer_to_place(x1, as: k, me.program.types[u].projectee)
      }

    default:
      let lhs = program.type(assignedTo: program[e].source)
      let rhs = program.type(assignedTo: e)

      // Trivial if the conversion does not involve any change of representation.
      if let s = program.types.unifiable(lhs, rhs) {
        assert(s.isEmpty)
        return lowered(lvalue: program[e].source)
      } else {
        unimplemented(program.format("conversion from '%T' to '%T'", [lhs, rhs]))
      }
    }
  }

  /// Implements `lower(lvalue:)` for inout expressions.
  private mutating func lowered(lvalue e: InoutExpression.ID) -> IRValue {
    lowered(lvalue: program[e].lvalue)
  }

  /// Implements `lower(lvalue:)` for name expressions.
  private mutating func lowered(lvalue e: NameExpression.ID) -> IRValue {
    let t = program.dealiasedType(assignedTo: e)

    switch program.declaration(referredToBy: e) {
    case .direct(let d) where program.isTypeDeclaration(d):
      return lowering(e, { $0._emitAccessTypeWitness(expressedBy: .init(e)) })

    case .direct(let d):
      return lowering(e, { $0._emit(useOf: d, typed: t) })

    case .member(let d):
      // Emit the receiver.
      let q = lowered(lvalue: program[e].qualification!)
      return lowering(e, { $0._property(d, of: q, as: t) })

    case .builtin(.selfAlias):
      return lowering(e, { $0._emitAccessTypeWitness(t) })

    case let d:
      unimplemented("lowering for \(program.show(d))")
    }
  }

  /// Implements `lower(lvalue:)` for static calls.
  private mutating func lowered(lvalue e: StaticCall.ID) -> IRValue {
    if program.isTypeDeclarationReference(program[e].callee) {
      return lowering(e, { $0._emitAccessTypeWitness(expressedBy: .init(e)) })
    } else {
      unimplemented("static call")
    }
  }

  /// Implements `lower(lvalue:)` for tuple member selections.
  private mutating func lowered(lvalue e: TupleMember.ID) -> IRValue {
    let v = lowered(lvalue: program[e].parent)
    let i = program[e].member.value
    return lowering(e, { $0._subfield(v, at: [i]) })
  }

  /// Returns the value denoted by `e`, which applies a built-in constructor `f` for converting
  /// a scalar literals to a standard library type.
  private mutating func loweredBuiltinScalarLiteralConversion(
    _ e: Call.ID, applying f: Program.StandardLibraryEntity
  ) -> IRValue {
    // There must be exactly one argument.
    let source = program[e].arguments.uniqueElement!
    let target = program.type(assignedTo: e)

    // Emit the conversion.
    switch f {
    case .expressibleByIntegerLiteralInit:
      let s = program.cast(source.value, to: IntegerLiteral.self)!
      return loweredBuiltinIntegerLiteralConversion(from: s, to: target)
    case .expressibleByFloatingPointLiteralInit:
      let s = program.cast(source.value, to: FloatingPointLiteral.self)!
      return loweredBuiltinFloatingPointLiteralConversion(from: s, to: target)

    default:
      unreachable("unexpected call to '\(program.show(e))' applied to '\(f)'")
    }
  }

  /// Returns the value denoted by `source` interpreted as the integer type `target`, defined in
  /// the standard library.
  ///
  /// Standard library integer are thin wrappers around a machine type. For instance, `Int8` wraps
  /// a single `Builtin.i8` property. This method returns the value of that property converted from
  /// an integer literal.
  private mutating func loweredBuiltinIntegerLiteralConversion(
    from source: IntegerLiteral.ID, to target: AnyTypeIdentity
  ) -> IRValue {
    let value = BigInt(hyloLiteral: program[source].value)!

    switch target {
    case program.standardLibraryType(.int), program.standardLibraryType(.uint):
      return .integer(value, program.types.demand(MachineType.word))
    case program.standardLibraryType(.int8), program.standardLibraryType(.uint8):
      return .integer(value, program.types.demand(MachineType.i(8)))
    case program.standardLibraryType(.int16), program.standardLibraryType(.uint16):
      return .integer(value, program.types.demand(MachineType.i(16)))
    case program.standardLibraryType(.int32), program.standardLibraryType(.uint32):
      return .integer(value, program.types.demand(MachineType.i(32)))
    case program.standardLibraryType(.int64), program.standardLibraryType(.uint64):
      return .integer(value, program.types.demand(MachineType.i(64)))
    default:
      program.unexpected(target)
    }
  }

  /// Returns the value denoted by `source` interpreted as the floating point
  /// type `target`, defined in the standard library.
  ///
  /// Standard library floating point types are thin wrappers around a machine type. For instance,
  /// `Float32` wraps a single `Builtin.float32` property. This method returns the value of that
  /// property converted from a floating point number literal.
  private mutating func loweredBuiltinFloatingPointLiteralConversion(
    from source: FloatingPointLiteral.ID, to target: AnyTypeIdentity
  ) -> IRValue {
    let value = program[source].value.sans("_")

    switch target {
    case program.standardLibraryType(.float32):
      return .floatingPoint(literal: value, program.types.demand(.float32))
    case program.standardLibraryType(.float64):
      return .floatingPoint(literal: value, program.types.demand(.float64))
    default:
      program.unexpected(target)
    }
  }

  /// Returns the identity of the function lowering `d`, declaring it if necessary.
  ///
  /// `d` identifies the declaration of a function, subscript, or conformance.
  private mutating func demandLoweredDeclaration(
    functionOrConformance d: DeclarationIdentity
  ) -> IRFunction.ID {
    let name = IRFunction.Name.lowered(d)
    if let i = program[module].ir.functions.index(forKey: name) {
      return i
    }

    let a = program.anchorForDiagnostics(about: d)
    let s = prototype(functionOrConformance: d)
    return program[module].ir.addFunction(IRFunction(name: name, anchor: a, signature: s))
  }

  /// Returns the identity of the function lowering the implementation of `requirement` belonging
  /// to `conformance`, which defines a witness applied to `arguments`.
  private mutating func demandLoweredDeclaration(
    implementationOf requirement: DeclarationIdentity, synthesized isSynthesized: Bool,
    for conformance: ConformanceDeclaration.ID, _ arguments: TypeArguments
  ) -> IRFunction.ID {
    let name: IRFunction.Name =
      isSynthesized
      ? .synthesized(requirement, arguments)
      : .implementation(requirement, conformance, arguments)

    // Did we already declare the function?
    if let i = program[module].ir.functions.index(forKey: name) { return i }

    // The signature of the function is defined as the signature of the requirement as though it
    // had been declared in the scope of the conformance declaration. We do not instantiate that
    // signature with the conformance's type arguments to keep it abstract, which is necessary to
    // provide a uniform calling convention in existentialized functions.
    let us = accumulatedGenericParameters(visibleFrom: .init(node: conformance))
    let ts = program.withTyper(typing: requirement.module) { (tp) in
      tp.genericParameters(requirement) + us
    }

    let signature = prototype(functionOrConformance: requirement)
    let signatureWithContext = IRFunction.Signature(
      typeParameters: ts,
      termParameters: signature.termParameters,
      output: signature.output)

    let a = program.anchorForDiagnostics(about: conformance)
    return program[module].ir.addFunction(
      IRFunction(name: name, anchor: a, signature: signatureWithContext))
  }

  /// Returns the identity of the constructor lowering `d`, declaring it if necessary.
  private mutating func demandLoweredDeclaration(
    constructor d: EnumCaseDeclaration.ID
  ) -> IRFunction.ID {
    let name = IRFunction.Name.lowered(.init(d))
    if let i = program[module].ir.functions.index(forKey: name) {
      return i
    }

    // The constructor takes each associated value as a sink parameter.
    let ts = accumulatedGenericParameters(visibleFrom: .init(node: d))
    var ps: [IRParameter] = .init(minimumCapacity: program[d].parameters.count + 1)
    for p in program[d].parameters {
      let t = program.dealiasedType(assignedTo: p, assuming: RemoteType.self)
      let u = program.types[t]
      ps.append(IRParameter(type: u.projectee, access: u.access, declaration: .init(p)))
    }

    // The constructor returns an instance of the containing enum.
    let s = program.parent(containing: d).node!
    let e = program.dealiasedType(assignedTo: s, assuming: Metatype.self)
    ps.append(.init(type: program.types[e].inhabitant, access: .set, declaration: nil))

    let newFunction = IRFunction(
      name: name,
      anchor: program.anchorForDiagnostics(about: d),
      signature: .init(typeParameters: ts, termParameters: ps, output: .indirect))
    return program[module].ir.addFunction(newFunction)
  }

  /// Returns the IR variable lowering the global binding `d`, declaring it if necessary.
  private mutating func demandLoweredDeclaration(
    variable d: BindingDeclaration.ID
  ) -> IRGlobal {
    let name = IRGlobal.Name.lowered(d)
    if let g = program[module].ir.variables[name] {
      return g
    }

    let p = program[d].pattern
    assert(!program.isLocal(d))
    assert(program[p].introducer.value == .let)

    // Declare the global's initializer.
    let t = program.types.dealiased(program.type(assignedTo: d))
    let o = IRParameter(type: t, access: .set, declaration: nil)
    let newFunction = IRFunction(
      name: .initializer(d),
      anchor: program.anchorForDiagnostics(about: d),
      signature: .init(typeParameters: [], termParameters: [o], output: .indirect))
    let initializer = program[module].ir.addFunction(newFunction)

    // Declare the global itself.
    let n = program[module].ir[initializer].name
    let g = IRGlobal(name: name, storageType: t, alignment: .preferred, initializer: .function(n))
    program[module].ir.addGlobal(g)
    return g
  }

  /// Returns a IR variable assigned to the type witness of `t`, which is a closed type.
  private mutating func demandGlobalTypeWitness(
    _ t: AnyTypeIdentity
  ) -> IRGlobal {
    let u = program.types.dealiased(t)

    let name = IRGlobal.Name.witness(u)
    if let g = program[module].ir.variables[name] {
      return g
    }

    let w = program.types.demand(Metatype(inhabitant: u))
    let g = IRGlobal(
      name: name, storageType: w.erased, alignment: .preferred, initializer: .typeWitness(u))
    program[module].ir.addGlobal(g)
    return g
  }

  /// Returns a reference to a function implementing a built-in tuple conformance of type `t`.
  ///
  /// `t` has the form `<T...> P<T> => ... => P<A>` where `A` is the type of a tuple whose members
  /// are instances of the types in `T...` and `P` is a trait for which the conformance of a whole
  /// can be synthesized from the conformance of its parts.
  private mutating func demandBuiltinTupleConformanceReference(_ t: AnyTypeIdentity) -> IRValue {
    let (context, witness) = program.types.contextAndHead(t)
    let (concept, witnessArguments) = program.types.seenAsTraitApplication(witness)!
    let d = program.types[concept].declaration
    let n = IRFunction.Name.synthesized(.init(d), witnessArguments)

    // Did we already declare the conformance?
    if let i = program[module].ir.functions.index(forKey: n) {
      return .function(n, program.types.demand(program[module].ir[i].signature))
    }

    // The conformance has type `<T...> P<T> => ... => P<A>`.
    assert(program.isStructurallySynthesizable(conformanceTo: d))
    let conformanceSignature = IRFunction.Signature(
      typeParameters: context.parameters,
      termParameters: context.usings
        .map({ (u) in IRParameter(type: u, access: .let, declaration: nil) }),
      output: .remote(.let, witness))

    // Define the conformance in the current module. Identical definitions will be fused later.
    let k = program.anchor(at: program[d].site, in: program.parent(containing: d))
    let i = program[module].ir.addFunction(
      IRFunction(name: n, anchor: k, signature: conformanceSignature))

    defining(i, at: k) { (me) in
      let requirements = me.program.requirements(of: concept)
      var entries: [IRValue] = .init(minimumCapacity: requirements.all.count)

      for r in requirements.conformances {
        let w = me.demandBuiltinTupleRefinement(
          implementing: r, forConformanceParameterizedBy: context,
          declaringWitnessInstantiatedWith: witnessArguments)
        entries.append(w)
      }

      for r in requirements.members {
        let w = me.demandBuiltinTupleMember(
          implementing: r, forConformanceParameterizedBy: context,
          declaringWitnessInstantiatedWith: witnessArguments)
        entries.append(w)
      }

      // Capture the conformance's term parameters in the witness table.
      var captures: [IRValue] = []
      for (i, p) in me.currentFunction.signature.termParameters.enumerated() {
        assert(p.access == .let, "unexpected `\(p.access)`-bound conformance parameter")
        captures.append(me._access([.let], from: .parameter(i)))
      }

      // The witness table may be generic.
      let ts = TypeArguments.init(mapping: context.parameters, to: \.erased)
      let x0 = me._witness_table(
        instantiatedWith: ts, aggregating: entries, capturing: captures, as: witness)
      let x1 = me._access([.let], from: x0)
      me._yield(x1)
      me._end(IRAccess.self, openedBy: x1)
      me._return()
    }

    return .function(n, program.types.demand(conformanceSignature))
  }

  /// Generates IR projecting a witness implementing the requirement `r` for a built-in tuple
  /// conformance parameterized by `c` and producing instances of a trait instantiated with `a`.
  private mutating func demandBuiltinTupleRefinement(
    implementing r: ConformanceDeclaration.ID,
    forConformanceParameterizedBy c: ContextClause,
    declaringWitnessInstantiatedWith a: TypeArguments
  ) -> IRValue {
    let base = program.type(assignedTo: r)
    let u = program.types.substitute(a, in: base)
    let v = program.types.introduce(c, into: u)
    let f = demandBuiltinTupleConformanceReference(v)

    let x = c.parameters.enumerated().map { (i, p) in
      let y = program.types.substitute([a.parameters[0]: p.erased], in: base)
      return _implementation(.init(r), in: .parameter(i), as: y)
    }

    let g = _type_apply(f, to: .init(mapping: c.parameters, to: \.erased))
    return _project(g, x, afterFormingAccesses: true)
  }

  /// Generates a reference to a function implementing the requirement `r` for a built-in tuple
  /// conformance parameterized by `c` and producing instances of a trait instantiated with `a`.
  private mutating func demandBuiltinTupleMember(
    implementing r: DeclarationIdentity,
    forConformanceParameterizedBy c: ContextClause,
    declaringWitnessInstantiatedWith a: TypeArguments
  ) -> IRValue {
    let signature = prototype(functionOrConformance: r)
    let signatureWithContext = IRFunction.Signature(
      typeParameters: c.parameters,
      termParameters: signature.termParameters,
      output: signature.output)
    let implementation = program[module].ir.addFunction(
      IRFunction(
        name: .synthesized(r, a), anchor: currentAnchor,
        signature: signatureWithContext))
    return functionReference(to: implementation)
  }

  /// Returns the term parameters and return type of `d`'s lowered representation.
  private mutating func prototype(
    functionOrConformance d: DeclarationIdentity
  ) -> IRFunction.Signature {
    if let n = program.cast(d, to: ConformanceDeclaration.self) {
      return prototype(conformance: n)
    } else {
      return prototype(function: d, usedMutably: false)
    }
  }

  /// Returns the term parameters and return type of `d`'s lowered representation.
  ///
  /// `d` declares a conformance. The result includes the usings of `d`. If `d` an an abstract
  /// given (i.e., a given declared as a trait requirement) these usings are preceded by an
  /// additional parameter accepting an instance of the containing trait.
  private mutating func prototype(
    conformance d: ConformanceDeclaration.ID
  ) -> IRFunction.Signature {
    let witness = program.types.contextAndHead(program.type(assignedTo: d))
    let types = accumulatedGenericParameters(visibleFrom: program.castToScope(d)!)
    var terms: [IRParameter] = []

    // If the conformance declares an abstract given, it is lowered to a function that accepts a
    // witness of conformance to the enclosing trait first.
    if let enclosure = program.traitRequiring(d) {
      let s = program.withTyper(typing: module) { (tp) in tp.typeOfTraitSelf(in: enclosure) }
      let t = program.types.dealiased(s)
      terms.append(IRParameter(type: t, access: .let, declaration: nil))
    }

    // The using parameters of the conformance come next.
    assert(witness.context.usings.count == program[d].contextParameters.usings.count)
    for p in program[d].contextParameters.usings {
      terms.append(loweredUsingParameter(p))
    }

    return .init(typeParameters: types, termParameters: terms, output: .remote(.let, witness.head))
  }

  /// Returns the signature of `d`'s lowered representation.
  ///
  /// `d` declares a function or subscript. The result includes the usings, captures, and explicit
  /// parameters of `d`, in that order.
  private mutating func prototype(
    function d: DeclarationIdentity, usedMutably: Bool
  ) -> IRFunction.Signature {
    let typeOfDeclaration = program.types.contextAndHead(program.type(assignedTo: d))
    let shape = program.types.seenAsTermAbstraction(typeOfDeclaration.head)!
    let types = accumulatedGenericParameters(visibleFrom: program.castToScope(d)!)
    var terms: [IRParameter] = []

    // Parameters of memberwise initializers have no explicit declaration.
    if program.isMemberwiseInitializer(d) {
      for p in program.types[shape].inputs {
        let t = program.types.dealiased(p.type)
        terms.append(IRParameter(type: t, access: p.access, declaration: nil))
      }
    }

    // Other declarations have capture and parameter lists.
    else {
      let parameters = program.parametersAndCaptures(of: d)
      unimplemented(if: !parameters.captures.isEmpty, "functions with captures")

      // If `d` implements a requirement in a conformance declaration, the parameters of that
      // declaration come first.
      if let enclosure = program.conformanceDeclaring(member: d) {
        for p in program[enclosure].contextParameters.usings {
          terms.append(loweredUsingParameter(p))
        }
      }

      // Using parameters come next.
      for p in parameters.usings {
        terms.append(loweredUsingParameter(p))
      }

      // If `d` is a trait requirement, the trait receiver comes next.
      if let c = program.traitRequiring(d) {
        let t = program.withTyper(typing: c.module, { (tp) in tp.typeOfTraitSelf(in: c) })
        let u = program.types.dealiased(t)
        terms.append(IRParameter(type: u, access: .let, declaration: nil))
      }

      // Explicit parameters come next.
      for p in parameters.explicit {
        let t = program.dealiasedType(assignedTo: p, assuming: RemoteType.self)
        let u = program.types.dealiased(program.types[t].projectee)
        let k = program.types[t].access.unlessAuto(program.types[shape].effect)
        assert((k != .auto) || program.tag(of: d) == FunctionBundleDeclaration.self)
        terms.append(IRParameter(type: u, access: k, declaration: .init(p)))
      }
    }

    // Return register comes last.
    let r = program.types.resultOfApplying(typeOfDeclaration.head, mutably: usedMutably)!
    let s = program.types.dealiased(r)
    if program.types[shape].style == .parenthesized {
      terms.append(IRParameter(type: s, access: .set, declaration: nil))
      return .init(typeParameters: types, termParameters: terms, output: .indirect)
    } else {
      let output = IRFunction.Output.remote(program.types[shape].effect, s)
      return .init(typeParameters: types, termParameters: terms, output: output)
    }
  }

  /// Returns the lowered declaration of `p`, which introduces a using parameter.
  private mutating func loweredUsingParameter(_ p: DeclarationIdentity) -> IRParameter {
    let t = program.type(assignedTo: p)
    let u = program.types.dealiased(t)

    if let b = program.cast(p, to: BindingDeclaration.self) {
      let (k, v) = program.implicit(introducedBy: b)
      return IRParameter(type: u, access: .init(k), declaration: .init(v))
    } else {
      return IRParameter(type: u, access: .let, declaration: .init(p))
    }
  }

  // MARK: Context

  /// The basic blocks to which loop control statements may jump.
  private struct LoopLabels {

    /// The basic block representing the start of a loop iteration.
    let head: IRBlock.ID

    /// The basic block to which the loop exits.
    let exit: IRBlock.ID

  }

  /// The context in which instructions are inserted.
  private struct InsertionContext {

    /// The function in which new instructions are inserted.
    var function: IRFunction? = nil

    /// Where new instructions are inserted in `function`.
    var point: InsertionPoint? = nil

    /// The region in the source code to which inserted instructions are associated.
    var anchor: Anchor? = nil

    /// The head and exit of the innermost loop.
    var innermostLoop: LoopLabels? = nil

  }

  /// The description of the next action a program should execute.
  private enum ControlFlow: Equatable {

    /// Move to the next statement.
    case next

    /// Return from the current function.
    case `return`(Return.ID)

    /// Break or continue from the innermost loop.
    case loopControl

  }

  /// The function of the current insertion context, assuming it is defined.
  private var currentFunction: IRFunction {
    insertionContext.function!
  }

  /// The site with which new instructions should be associated.
  private var currentAnchor: Anchor {
    insertionContext.anchor!
  }

  /// Associates the entity declared by `d` with the value `v` in the current function.
  public mutating func associate(_ d: DeclarationIdentity, with v: IRValue) {
    insertionContext.function!.associate(d, with: v)
  }

  /// Returns the result of calling `action` on a copy of `self` with a cleared insertion context.
  ///
  /// Use this method to wrap the lowering of a function or subscript to save the current insertion
  /// context and restore it once `action` returns.
  private mutating func withClearContext<T>(_ action: (inout Self) -> T) -> T {
    var c = InsertionContext()
    swap(&c, &insertionContext)
    let r = action(&self)
    swap(&c, &insertionContext)
    return r
  }

  /// Returns the result of calling `action` on `self` with the insertion anchor set at `n`.
  private mutating func lowering<T: SyntaxIdentity, R>(
    _ n: T, _ action: (inout Self) -> R
  ) -> R {
    lowering(at: program[n].site, in: program.parent(containing: n), action)
  }

  /// Returns the result of calling `action` on `self` with the insertion anchor set after `n`.
  private mutating func lowering<T: SyntaxIdentity, R>(
    after n: T, _ action: (inout Self) -> R
  ) -> R {
    lowering(at: .empty(at: program[n].site.end), in: program.parent(containing: n), action)
  }

  /// Returns the result of calling `action` on `self` with the given insertion anchor.
  private mutating func lowering<R>(
    at site: SourceSpan, in scope: ScopeIdentity, _ action: (inout Self) -> R
  ) -> R {
    var a = program.anchor(at: site, in: scope) as Optional
    swap(&a, &insertionContext.anchor)
    let r = action(&self)
    swap(&a, &insertionContext.anchor)
    return r
  }

  /// Returns the result of calling `action` on `self` with the given insertion anchor.
  private mutating func lowering<R>(
    at anchor: Anchor, _ action: (inout Self) -> R
  ) -> R {
    var a = anchor as Optional
    swap(&a, &insertionContext.anchor)
    let r = action(&self)
    swap(&a, &insertionContext.anchor)
    return r
  }

  /// Returns the result of calling `action` on `self` with the insertion context configured to
  /// emit new instructions at `p` in `f`, anchoring them to `a`.
  internal mutating func lowering<R>(
    _ p: InsertionPoint, anchoredTo a: Anchor, in f: inout IRFunction, _ action: (inout Self) -> R
  ) -> R {
    withClearContext { (me) in
      me.insertionContext.point = p
      me.insertionContext.anchor = a
      me.insertionContext.function = consume f
      defer { f = me.insertionContext.function.sink() }
      return action(&me)
    }
  }

  /// Returns the result of calling `action` on `self` with the insertion context configured to
  /// emit new instructions before `i`, which is in `f`.
  internal mutating func lowering<R>(
    before i: AnyInstructionIdentity, in f: inout IRFunction, _ action: (inout Self) -> R
  ) -> R {
    let a = f.at(i).anchor
    return lowering(.before(i), anchoredTo: a, in: &f, action)
  }

  /// Returns the result of calling `action` on `self` with the insertion context configured to
  /// emit new instructions after `i`, which is in `f`.
  internal mutating func lowering<R>(
    after i: AnyInstructionIdentity, in f: inout IRFunction, _ action: (inout Self) -> R
  ) -> R {
    let a = f.at(i).anchor
    if let j = f.instruction(after: i) {
      return lowering(.before(j), anchoredTo: a, in: &f, action)
    } else {
      return lowering(.end(of: f.block(defining: i)), anchoredTo: a, in: &f, action)
    }
  }

  /// Returns the result of calling `action` on `self` with the insertion context configured to
  /// emit new instructions in `f`.
  ///
  /// The insertion context in which `action` is called only defines the function in which new
  /// instructions are emitted. An insertion point and an anchor have to be configured before
  /// methods prefixed by an underscore can be called.
  private mutating func lowering<R>(
    into f: IRFunction.ID, _ action: (inout Self) -> R
  ) -> R {
    let function = program[module].ir[f].move()

    return withClearContext { (me) in
      me.insertionContext.function = consume function
      defer {
        // Once `action` returns, the insertion context contains the function that was originally
        // moved out of the program. We have to put it back.
        let defined = me.insertionContext.function.sink()
        me.program[me.module].ir[f].take(definition: defined)
      }
      return action(&me)
    }
  }

  /// Returns the result of calling `action` on `self` with the insertion context configured to
  /// emit new instructions at `anchor` in the entry of `f`, which is not yet defined.
  private mutating func defining<R>(
    _ f: IRFunction.ID, at anchor: Anchor, _ action: (inout Self) -> R
  ) -> R {
    lowering(into: f) { (me) in
      assert(!me.insertionContext.function!.isDefined, "function is already defined")
      me.insertionContext.point = .end(of: me.insertionContext.function!.addBlock())
      me.insertionContext.anchor = anchor
      return action(&me)
    }
  }

  /// A callback for `visit(_:nextTo:at:calling:)`.
  private typealias PatternVisitor = (
    _ me: inout Self,
    _ pattern: PatternIdentity,
    _ scrutinee: ExpressionIdentity,
    _ path: IndexPath
  ) -> Void

  /// Calls `visitor` on each sub-pattern of `pattern` that corresponds to a sub-expressions in
  /// `scrutine`, along with the path to this sub-pattern relative to `path`.
  ///
  /// Use this method to visit a pattern side by side with a corresponding scrutinee and perform an
  /// action for each pair. Children of tuple patterns are visited in pre-order if and only if the
  /// corresponding expression is also a tuple with the same arity. Otherwise, `visitor` is called
  /// on the tuple and the sub-patterns are not visited.
  private mutating func visit(
    _ pattern: PatternIdentity, nextTo scrutinee: ExpressionIdentity, at path: IndexPath,
    calling visitor: PatternVisitor
  ) {
    switch program.tag(of: pattern) {
    case BindingPattern.self:
      let p = program.castUnchecked(pattern, to: BindingPattern.self)
      visit(p, nextTo: scrutinee, at: path, calling: visitor)
    case TuplePattern.self:
      let p = program.castUnchecked(pattern, to: TuplePattern.self)
      visit(p, nextTo: scrutinee, at: path, calling: visitor)
    default:
      visitor(&self, pattern, scrutinee, path)
    }
  }

  /// Implements `visit(_:nextTo:at:calling:)` for `BindingPattern`.
  private mutating func visit(
    _ pattern: BindingPattern.ID, nextTo scrutinee: ExpressionIdentity, at path: IndexPath,
    calling visitor: PatternVisitor
  ) {
    visit(program[pattern].pattern, nextTo: scrutinee, at: path, calling: visitor)
  }

  /// Implements `visit(_:nextTo:at:calling:)` for `TuplePattern`.
  private mutating func visit(
    _ pattern: TuplePattern.ID, nextTo scrutinee: ExpressionIdentity, at path: IndexPath,
    calling visitor: PatternVisitor
  ) {
    guard
      let s = program.cast(scrutinee, to: TupleLiteral.self),
      program[s].elements.count == program[pattern].elements.count
    else {
      return visitor(&self, .init(pattern), scrutinee, path)
    }

    for i in program[pattern].elements.indices {
      let lhs = program[pattern].elements[i]
      let rhs = program[s].elements[i]
      visit(lhs, nextTo: rhs, at: path.appending(i), calling: visitor)
    }
  }

  /// Reports the diagnostic `d`.
  private mutating func report(_ d: Diagnostic) {
    program[module].addDiagnostic(d)
  }

  /// Reports a diagnostic related to `n` with the given level and message.
  private mutating func report<T: SyntaxIdentity>(_ l: Diagnostic.Level, _ m: String, about n: T) {
    report(.init(l, m, at: program.spanForDiagnostic(about: n)))
  }

  /// Reports a diagnostic with the given level and message at the current insertion anchor.
  private mutating func _report(_ l: Diagnostic.Level, _ m: String) {
    report(.init(l, m, at: program.span(currentAnchor)))
  }

  // MARK: Instruction builders

  /// The way in which accesses to the arguments of an `apply` or `project` instruction should be
  /// handled by the instruction builder.
  internal enum ArgumentAccessHandling {

    /// Nothing to do; argument values are already accesses.
    case identity

    /// Accesses should be formed but not closed.
    case form

    /// Accesses should be formed and closed.
    case formAndClose

  }

  /// Inserts `instruction` into `self.module` at `self.insertionContext.point` and returns its
  /// result the register assigned by `instruction`, if any.
  @discardableResult
  internal mutating func insert<T: Instruction>(_ instruction: T) -> IRValue? {
    modify(&insertionContext.function!) { [p = insertionContext.point!] (f) in
      let i: AnyInstructionIdentity = switch p {
      case .before(let i):
        f.insert(instruction, before: i)
      case .end(let b):
        f.append(instruction, to: b)
      }
      return f.definition(i)
    }
  }

  /// Inserts an `access` instruction.
  internal mutating func _access(_ k: AccessEffectSet, from source: IRValue) -> IRValue {
    assert(!k.isEmpty)
    assert(currentFunction.isPlace(source))
    return insert(IRAccess(capabilities: k, source: source, anchor: currentAnchor))!
  }

  /// Inserts an `alloca` instruction for allocating storage of a type known at compile-time.
  ///
  /// - Parameters:
  ///   - storage: The type of the values for which the storage is allocated.
  ///   - alignment: The alignment of the allocated storage, which defaults to the preferred
  ///     alignment of `storage` on the compilation target.
  ///   - inEntry: `true` iff the instruction should be inserted at the start of the current
  ///     functions' entry rather than at the current insertion point.
  internal mutating func _alloca(
    _ storage: AnyTypeIdentity, alignment: IRAlignment = .preferred, inEntry: Bool = false
  ) -> IRValue {
    let t = program.types.dealiased(storage)
    let s = IRAlloca(
      staticallySized: t, alignment: alignment,
      anchor: currentAnchor)

    if inEntry {
      return modify(&insertionContext.function!) { (f) in
        let i = f.prepend(s, to: f.entry!)
        return f.definition(i)!
      }
    } else {
      return insert(s)!
    }
  }

  /// Inserts an `alloca` instruction for allocating storage of a type known at run-time.
  ///
  /// - Parameters:
  ///   - storage: The type of the values for which the storage is allocated.
  ///   - alignment: The alignment of the allocated storage, which defaults to the preferred
  ///     alignment of `storage` on the compilation target.
  ///   - inEntry: `true` iff the instruction should be inserted at the start of the current
  ///     functions' entry rather than at the current insertion point.
  internal mutating func _alloca(
    _ witness: IRValue, as storage: AnyTypeIdentity, alignment: IRAlignment = .preferred
  ) -> IRValue {
    let t = program.types.dealiased(storage)
    let s = IRAlloca(
      dynamicallySized: t, witness: witness, alignment: alignment,
      anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `apply` instruction, handling the accesses to `callee`'s arguments according to the
  /// policy specified by `argumentAccesses`.
  internal mutating func _apply(
    _ callee: IRValue, _ arguments: [IRValue], into result: IRValue,
    argumentAccesses: ArgumentAccessHandling
  ) {
    let t = currentFunction.type(of: callee)
    let u = program.types.seenAsTermAbstraction(t)!
    assert(!program.types.hasContext(t))
    assert(program.types[u].inputs.count == arguments.count)

    var xs = arguments
    var last = result

    if argumentAccesses != .identity {
      _emitArgumentAccesses(&xs, toApplyOrProject: callee, typed: u)
      last = _access([.set], from: result)
    }

    let s = IRApply(callee: callee, arguments: xs, result: last, anchor: currentAnchor)
    insert(s)

    if argumentAccesses == .formAndClose {
      _end(IRAccess.self, openedBy: last)
      for x in xs.reversed() { _end(IRAccess.self, openedBy: x) }
    }
  }

  /// Calls `f(arguments...)`, where `f` has type `t`.
  internal mutating func _apply_builtin(
    _ callee: BuiltinFunction, ofType t: Arrow.ID, to arguments: [IRValue]
  ) -> IRValue {
    assert(program.types[t].inputs.count == arguments.count)
    let p = program.types[t].inputs.map(\.access)
    let s = IRApplyBuiltin(
      callee: callee, inputs: p, output: program.types[t].output, arguments: arguments,
      anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `assume_state` instruction.
  internal mutating func _assume_state(_ s: IRValue, initialized: Bool) {
    let x = _access([initialized ? .set : .sink], from: s)
    insert(IRAssumeState(storage: x, initialized: initialized, anchor: currentAnchor))
    _end(IRAccess.self, openedBy: x)
  }

  /// Inserts a `br` instruction.
  internal mutating func _br(_ target: IRBlock.ID) {
    insert(IRBranch(target: target, anchor: currentAnchor))
  }

  /// Inserts a `case` instruction.
  internal mutating func _case(
    _ d: EnumCaseDeclaration.ID, of s: IRValue
  ) -> IRValue {
    let e = program.parent(containing: d, as: EnumDeclaration.self)!
    let t = program.types.demand(OpaqueType.payload(e))
    let s = IRCase(source: s, payload: d, opaquePayloadType: t, anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `condbr` instruction branching to `onSuccess` when `condition` is non-zero and to
  /// `onFailure` otherwise.
  internal mutating func _condbr(
    _ condition: IRValue, _ onSuccess: IRBlock.ID, _ onFailure: IRBlock.ID
  ) {
    let s = IRConditionalBranch(
      condition: condition, onSuccess: onSuccess, onFailure: onFailure,
      anchor: currentAnchor)
    insert(s)
  }

  /// Inserts a `condbr` instruction branching to `onSuccess` when `condition`, which is a place
  /// storing an instance of `Hylo.Bool`, denotes `true` and to `onFailure` otherwise.
  internal mutating func _condbr(
    bool condition: IRValue, _ onSuccess: IRBlock.ID, _ onFailure: IRBlock.ID
  ) {
    let b = _loadWrappedBuiltin(condition)
    return _condbr(b, onSuccess, onFailure)
  }

  /// Inserts an `end` instruction.
  internal mutating func _end<T: IRRegionEntry>(_: T.Type, openedBy start: IRValue) {
    assert(currentFunction.at(start.register!) is T)
    insert(T.End(start: start, anchor: currentAnchor))
  }

  /// Inserts an `enum_tag` instruction.
  internal mutating func _enum_tag(_ source: IRValue) -> IRValue {
    assert(currentFunction.isPlace(source))
    let tag = program.types.demand(MachineType.word)
    return insert(IREnumTag(source: source, tag: tag, anchor: currentAnchor))!
  }

  /// Inserts a `global_access` instruction.
  internal mutating func _global_access(_ source: IRGlobal) -> IRValue {
    insert(IRGlobalAccess(source: source, anchor: currentAnchor))!
  }

  /// Inserts an `implementation` instruction.
  internal mutating func _implementation(
    _ requirement: DeclarationIdentity, in table: IRValue, as interface: AnyTypeIdentity
  ) -> IRValue {
    let t = program.types.dealiased(interface)
    let s = IRImplementation(
      table: table, requirement: requirement, interface: t, anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `load` instruction.
  internal mutating func _load(_ source: IRValue) -> IRValue {
    assert(currentFunction.isPlace(source))
    return insert(IRLoad(source: source, anchor: currentAnchor))!
  }

  /// Inserts a `memcpy` instruction.
  internal mutating func _memory_copy(_ source: IRValue, to target: IRValue) {
    assert(currentFunction.isPlace(source))
    assert(currentFunction.isPlace(target))
    insert(IRMemoryCopy(source: source, target: target, anchor: currentAnchor))
  }

  /// Inserts a `move` instruction.
  internal mutating func _move(_ source: IRValue, to target: IRValue) {
    assert(currentFunction.isPlace(source))
    assert(currentFunction.isPlace(target))
    insert(IRMove(source: source, target: target, anchor: currentAnchor))
  }

  /// Inserts a `place_cast` instruction.
  internal mutating func _place_cast<T: TypeIdentity>(
    _ source: IRValue, as access: AccessEffect, _ target: T
  ) -> IRValue {
    // Nothing to do if the source is known to be an instance of `target`.
    let t = program.types.dealiased(target.erased)
    if currentFunction.type(of: source) == t {
      return source
    }

    let s = IRPlaceCast(source: source, access: access, target: t, anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `pointer_to_place` instruction.
  internal mutating func _pointer_to_place<T: TypeIdentity>(
    _ source: IRValue, as access: AccessEffect, _ target: T
  ) -> IRValue {
    let t = program.types.dealiased(target.erased)
    let s = IRPointerToPlace(source: source, access: access, target: t, anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `project` instruction.
  ///
  /// If `formAccesses` is `true`, an access is created on each argument before the projection,
  /// with the access effects defined by the type of `callee`'s parameters. Otherwise, each given
  /// argument is an access requesting the effect of the corresponding parameter.
  internal mutating func _project(
    _ callee: IRValue, _ arguments: consuming [IRValue], afterFormingAccesses formAccesses: Bool
  ) -> IRValue {
    let t = currentFunction.type(of: callee)
    let u = program.types.seenAsTermAbstraction(t)!
    assert(!program.types.hasContext(t))
    assert(program.types[u].inputs.count == arguments.count)

    if formAccesses {
      _emitArgumentAccesses(&arguments, toApplyOrProject: callee, typed: u)
    }

    let o = program.types.dealiased(program.types[u].output)
    let s = IRProject(
      callee: callee, arguments: arguments,
      access: program.types[u].effect,
      projectee: o,
      anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `property` instruction.
  internal mutating func _property(
    _ part: DeclarationIdentity, of whole: IRValue, as partType: AnyTypeIdentity
  ) -> IRValue {
    let t = program.types.dealiased(partType)
    let s = IRProperty(
      whole: whole, wholeWitness: nil, part: part, partType: t, anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `return` instruction.
  internal mutating func _return() {
    insert(IRReturn(anchor: currentAnchor))
  }

  /// Inserts a `store` instruction.
  internal mutating func _store(_ value: IRValue, to target: IRValue) {
    insert(IRStore(value: value, target: target, anchor: currentAnchor))
  }

  /// Inserts a `subfield` instruction.
  internal mutating func _subfield(_ whole: IRValue, at path: IndexPath) -> IRValue {
    // The instruction is equivalent to the identity if the path is empty.
    if path.isEmpty { return whole }

    let root = currentFunction.type(of: whole)
    let ts = program.withTyper(typing: module) { (tp) in
      path.reduce(into: [root]) { (t, p) in t.append(tp.fields(of: t.last!)![p]) }
    }

    var w = whole
    for (t, p) in zip(ts[1...], path) {
      let s = IRSubfield(whole: w, wholeWitness: nil, part: p, partType: t, anchor: currentAnchor)
      w = insert(s)!
    }

    return w
  }

  /// Inserts a `switch` instruction.
  internal mutating func _switch(on scrutinee: IRValue, to successors: [IRBlock.ID]) {
    assert(!successors.isEmpty)
    insert(IRSwitch(scrutinee: scrutinee, successors: successors, anchor: currentAnchor))
  }

  /// Inserts a `type_apply` instruction iff `arguments` is not empty.
  ///
  /// If `arguments` is not empty, then `callee` is a type abstraction (e.g., a generic function)
  /// whose parameters correspond to the keys in `arguments`, and the result is the application of
  /// this abstraction. Otherwise, the result is `callee`.
  internal mutating func _type_apply(
    _ callee: IRValue, to arguments: TypeArguments
  ) -> IRValue {
    if arguments.isEmpty { return callee }

    // The callee must have a universal type.
    guard
      let t = currentFunction.result(of: callee),
      let u = program.types.cast(t.type, to: UniversalType.self)
    else { badOperand() }

    // Compute the type substitution.
    let a = program.types.dealiased(arguments)
    let typeOfApplication = program.types.application(of: u, to: a)
    assert(!arguments.values.contains(.error), "invalid type arguments")
    assert(!program.types.hasContext(typeOfApplication), "illegal partial type application")

    let s = IRTypeApply(
      callee: callee, arguments: arguments, typeOfApplication: typeOfApplication,
      anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `type_witness` instruction projecting the witness of `t`.
  internal mutating func _type_witness(_ t: AnyTypeIdentity) -> IRValue {
    let w = program.types.demand(any: Metatype(inhabitant: t))
    let s = IRTypeWitness(
      constructor: t, arguments: [], typeOfApplication: w.erased,
      anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `type_witness` instruction projecting the witness of the type resulting from the
  /// application of `constructor` to `arguments`.
  internal mutating func _type_witness(
    _ constructor: UniversalType.ID, _ arguments: [IRValue]
  ) -> IRValue {
    assert(program.types[constructor].parameters.count == arguments.count)
    let a = TypeArguments(mapping: program.types[constructor].parameters) { (p) in
      program.types.demand(any: Metatype(inhabitant: p.erased))
    }

    let t = program.types.application(of: constructor, to: a)
    let w = program.types.demand(any: Metatype(inhabitant: t))
    let s = IRTypeWitness(
      constructor: constructor.erased, arguments: arguments, typeOfApplication: w.erased,
      anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts an `unreachable` instruction.
  internal mutating func _unreachable() {
    insert(IRUnreachable(anchor: currentAnchor))
  }

  /// Inserts a `witness_table` instruction.
  internal mutating func _witness_table(
    instantiatedWith arguments: TypeArguments,
    aggregating entries: [IRValue], capturing captures: [IRValue],
    as type: AnyTypeIdentity
  ) -> IRValue {
    let s = IRWitnessTable(
      instantiatedWith: arguments, aggregating: entries, capturing: captures,
      as: program.types.dealiased(type),
      at: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `witness_table_capture` instruction.
  internal mutating func _witness_table_capture(
    _ index: Int, of witness: IRValue, as captureType: AnyTypeIdentity
  ) -> IRValue {
    let t = program.types.dealiased(captureType)
    let s = IRWitnessTableCapture(
      source: witness, index: index, captureType: t, anchor: currentAnchor)
    return insert(s)!
  }

  /// Inserts a `return` instruction.
  internal mutating func _yield(_ projectee: IRValue) {
    insert(IRYield(projectee: projectee, anchor: currentAnchor))
  }

  /// Returns the result of `action` applied with a projection of `self`, along with the identities
  /// of the instructions inserted by `action`.
  private mutating func _recordingInsertions<T>(
    _ action: (inout Self) -> T
  ) -> (T, [AnyInstructionIdentity]) {
    /// Returns the results of `action` along with the result of `enumerateInsertions`, which
    /// accepts the current insertion function and returns the identities of the instructions
    /// inserted by `action`.
    func doit(
      _ enumerateInsertions: (IRFunction) -> [AnyInstructionIdentity]
    ) -> (T, [AnyInstructionIdentity]) {
      let r = action(&self)
      return (r, enumerateInsertions(currentFunction))
    }

    switch insertionContext.point! {
    case .before(let j):
      if let i = currentFunction.instruction(before: j) {
        return doit({ (f) in f.instructions(after: i).prefix(while: { (k) in k != j }) })
      } else {
        let b = currentFunction.block(defining: j)
        return doit({ (f) in f.instructions(in: b).prefix(while: { (k) in k != j }) })
      }

    case .end(let b):
      if let i = currentFunction.blocks[b].last {
        return doit({ (f) in Array(f.instructions(after: i)) })
      } else {
        return doit({ (f) in Array(f.instructions(in: b)) })
      }
    }
  }

  /// Inserts the contents of `source` before `boundary`, which is in `target`, substituting the
  /// properties of copied instructions using `properties`.
  ///
  /// If `source` contains more than a single basic block, then all instructions from `boundary`
  /// are placed in a new basic block and return instructions from `source` are inlined as jumps
  /// to that block. If `source` contains exactly one basic block, then its return instructions
  /// are simply ignored.
  internal mutating func insert(
    contentsOf source: IRFunction,
    before boundary: AnyInstructionIdentity, in target: inout IRFunction,
    substitutingOperandsWith properties: consuming IRSubstitutionTable
  ) {
    // Define the block in which the source's entry will be emitted.
    properties[source.entry!] = target.block(defining: boundary)

    // Where control flow will jump on return.
    let after: IRBlock.ID = target.split(before: boundary)

    // Initialize the insertion context.
    var formerContext = InsertionContext(function: target.move())
    swap(&formerContext, &insertionContext)
    defer {
      target = insertionContext.function.sink()
      swap(&formerContext, &insertionContext)
    }

    // Create a new basic block in the target for each basic block in the source, except the entry.
    // Instructions in the latter are inserted after `boundary`.
    for b in source.blocks.addresses where b != source.entry {
      properties[b] = insertionContext.function!.addBlock()
    }

    // Use the dominance relationship to ensure definitions are visited before their uses.
    let dominance = DominatorTree(function: source, controlFlow: source.controlFlow())
    for b in dominance {
      insertionContext.point = .end(of: properties.blocks[b]!)
      for i in source.instructions(in: b) {
        // If next instruction returns, then jump to the "after" block if it's been defined or
        // simply ignore the instruction otherwise.
        if source.tag(of: i) == IRReturn.self {
          insertionContext.anchor = properties.anchor(source.at(i))
          _br(after)
        } else {
          _clone(i, from: source, substitutingOperandsWith: &properties)
        }
      }
    }
  }

  /// Inserts a copy of `i`, which is in `source`, at the current insertion point, substituting the
  /// properties of the copy using `properties`.
  ///
  /// If `i` defines a register, `properties[i]` is equal to the register defined by `i`'s copy
  /// after the call. Otherwise, `properties` is not modified.
  private mutating func _clone(
    _ i: AnyInstructionIdentity, from source: IRFunction,
    substitutingOperandsWith properties: inout IRSubstitutionTable
  ) {
    let original = source.at(i)
    let clone = type(of: original).init(original, substituting: properties)!
    if let r = insert(clone) {
      properties[.register(i)] = r
    }
  }

  // MARK: Helpers

  /// Creates a new basic block in the current function.
  private mutating func _addBlock() -> IRBlock.ID {
    insertionContext.function!.addBlock()
  }

  /// Inserts the IR for extracting the built-in value stored in an instance of `Hylo.Bool`.
  private mutating func _loadWrappedBuiltin(_ wrapper: IRValue) -> IRValue {
    assert(currentFunction.type(of: wrapper) == program.standardLibraryType(.bool))
    let x0 = _subfield(wrapper, at: [0])
    let x1 = _access([.let], from: x0)
    let x2 = _load(x1)
    _end(IRAccess.self, openedBy: x1)
    return x2
  }

  /// Generates IR for referring directly to `d`.
  ///
  /// If `applyNullary` is `true` and `d` refers to a nullary conformance declaration, the result
  /// is an application of corresponding lowered function.
  private mutating func _emit(
    useOf d: DeclarationIdentity, typed t: AnyTypeIdentity,
    applyingNullary applyNullary: Bool = true
  ) -> IRValue {
    // Is `d` already inserted into the local symbol table?
    if let s = currentFunction.binding(d) {
      return s
    }

    // Should `d` be hoisted?
    else if program.isLocal(d) {
      // Is `d` referring to a local variable that is not yet in scope?
      if let v = program.cast(d, to: VariableDeclaration.self) {
        // The only way to get here is if `v` has not been defined yet.
        _report(.error, "use of '\(program[v].identifier)' before its declaration")
        return .poison(program.types.ir(place: t))
      }

      unimplemented("lowering for \(program.debugName(of: d))")
    }

    switch program.tag(of: d) {
    case ConformanceDeclaration.self:
      let c = program.castUnchecked(d, to: ConformanceDeclaration.self)
      return _emit(referenceTo: c, applyingNullary: applyNullary)

    case EnumCaseDeclaration.self:
      let x0 = _alloca(t)
      _emitInitialize(x0, withConstantCase: program.castUnchecked(d, to: EnumCaseDeclaration.self))
      return x0

    case VariableDeclaration.self:
      // Since `d` wasn't in the local symbol table, we can assume it's a global symbol.
      return _emit(referenceToGlobal: program.castUnchecked(d, to: VariableDeclaration.self))

    default:
      program.unexpected(d)
    }
  }

  /// Generates IR for referring directly to `d`.
  ///
  /// If `applyNullary` is `true` and `d` refers to a nullary conformance declaration, the result
  /// is an application of corresponding lowered function.
  private mutating func _emit(
    referenceTo d: ConformanceDeclaration.ID, applyingNullary applyNullary: Bool
  ) -> IRValue {
    let f = demandLoweredDeclaration(functionOrConformance: .init(d))
    let g = functionReference(to: f)

    if program[module].ir[f].signature.termParameters.isEmpty && applyNullary {
      return _project(g, [], afterFormingAccesses: false)
    } else {
      return g
    }
  }

  /// Generates IR for referring to the global binding `d`.
  private mutating func _emit(
    referenceToGlobal d: VariableDeclaration.ID
  ) -> IRValue {
    assert(!program.isLocal(d))
    let b = program.bindingDeclaration(containing: d)!

    // Find the path from the root of the allocation to the variable being referred to. Note that
    // we can assume the recursive visit to be short since as global binding declarations usually
    // do not involve deep binding patterns.
    var p: IndexPath? = nil
    program.forEachVariable(introducedBy: b) { (v, q) in
      if d == v { p = q }
    }

    let g = demandLoweredDeclaration(variable: b)
    let x = _global_access(g)
    return _subfield(x, at: p!)
  }

  /// Generates IR for checking whether `pattern` matches `scrutinee` and returns the basic block
  /// in which control flow is transferred if it does.
  ///
  /// The pattern is visited in pre-order (innermost, left-to-right). Tests are emitted for each
  /// expression and extracting pattern, adding new basic blocks as necessary. The result is the
  /// last basic block inserted or, if `pattern` is irrefutable, the basic block containing the
  /// current insertion point.
  ///
  /// `witnesses` is a table mapping a type to a witness of its conformance to `Equatable`. It is
  /// extended by this method for each root expression in `pattern` for missing entries, emitting
  /// new witnesses at at `witnessInsertionPoint`. A diagnostic is reported and a trap is inserted
  /// if a conformance cannot be resolved. In that case, the result is `nil`.
  ///
  /// - Requires:
  ///   - `pattern` and `scrutinee` have the same type.
  ///   - `witnessInsertionPoint` dominates the current insertion point.
  private mutating func _emitMatch(
    pattern: PatternIdentity, scrutinee: IRValue, onFailure: IRBlock.ID,
    emittingWitnesses witnessInsertionPoint: InsertionPoint,
    reusing witnesses: inout [AnyTypeIdentity: IRValue],
  ) -> IRBlock.ID? {
    /// Returns
    func equatable(_ t: AnyTypeIdentity) -> IRValue? {
      // Did we already resolved the witness?
      if let w = witnesses[t] { return w }

      // Can we resolve a conformance to `Equatable`?
      else if let e = conformanceWitness(of: t, is: .equatable) {
        var p: InsertionPoint? = .some(witnessInsertionPoint)
        swap(&p, &insertionContext.point)
        let w = _emit(witness: e)
        witnesses[t] = w
        swap(&p, &insertionContext.point)
        return w
      }

      // No conformance.
      else { return nil }
    }

    switch program.tag(of: pattern) {
    case BindingPattern.self, ExtractorPattern.self, TuplePattern.self:
      unimplemented("pattern matching for \(program.tag(of: pattern))")

    case WildcardLiteral.self:
      // The pattern matches everything.
      return currentFunction.block(containing: insertionContext.point!)

    default:
      // The pattern is an expression whose value should be equal to the scrutinee.
      let s = currentFunction.type(of: scrutinee)
      guard let conformanceToEquatable = equatable(s) else {
        _emitTrap()
        return nil
      }

      let rhs = lowered(lvalue: program.castToExpression(pattern)!)
      let equals = program.standardLibraryDeclaration(.equatableEquals)
      let areEqual = _alloca(program.standardLibraryType(.bool))
      _emitApply(
        requirement: equals, implementedIn: conformanceToEquatable,
        to: [scrutinee, rhs], writingResultTo: areEqual)

      let onSuccess = _addBlock()
      _condbr(bool: areEqual, onSuccess, onFailure)
      return onSuccess
    }
  }

  /// Generates IR for forwarding the arguments of the current function to `implementation`.
  ///
  /// This method is called during the construction of a witness table to generate the definition
  /// of the current function, which is an interface function wrapping a call to `implementation`.
  private mutating func _emitCallRequirementImplementation(
    _ implementation: IRValue, with arguments: [IRValue],
    instantiatedWith conformerArguments: TypeArguments
  ) {
    let signature = program.types.contextAndHead(currentFunction.type(of: implementation))
    let shape = program.types.cast(signature.head, to: Arrow.self)!

    // Gather term arguments that should be forwarded to the implementation.
    var operands = Array(arguments)
    for i in 1 ..< currentFunction.signature.termParameters.count {
      operands.append(.parameter(i))
    }

    var ps = program.types[shape].inputs
    if !currentFunction.isSubscript {
      ps.append(.init(access: .set, type: program.types[shape].output))
    }

    for (i, p) in ps.enumerated() {
      if p.type != currentFunction.type(of: operands[i]) {
        operands[i] = _place_cast(operands[i], as: p.access, p.type)
      }
    }

    // Do the call.
    let callee = _type_apply(implementation, to: conformerArguments)
    if currentFunction.isSubscript {
      let x0 = _project(callee, operands, afterFormingAccesses: true)
      _yield(x0)
    } else {
      let x0 = operands.removeLast()
      _apply(callee, operands, into: x0, argumentAccesses: .form)
    }

    _return()
  }

  /// Generates IR for computing the lvalue referred to by `w`.
  private mutating func _emit(witness w: WitnessExpression) -> IRValue {
    let (abstraction, types, terms) = _emit(decompose: w)

    var result: IRValue
    switch abstraction.value {
    case .identity(let e):
      result = lowered(lvalue: e)
    case .reference(let d):
      result = _emit(useOf: d, typed: w.type, applyingNullary: false)
    case .typeApplication(let f, let a):
      let x0 = _emit(witness: f)
      result = _type_apply(x0, to: a)
    case .abstract:
      assert(w.type == currentFunction.result(of: .parameter(0))?.type)
      result = .parameter(0)
    case .builtin(.tupleConformance):
      result = demandBuiltinTupleConformanceReference(abstraction.type)
    default:
      fatalError()
    }

    // Type arguments always apply first.
    result = _type_apply(result, to: types)

    // Witnesses referring to a nullary conformance declaration have to be applied. In this case
    // the type of `result` should have the form `() -> P<T>`, where `P<T>` is the type of the
    // witness we're supposed to return.
    let expected = program.types.dealiased(w.type)
    if !terms.isEmpty || (currentFunction.type(of: result) != expected) {
      result = _project(result, terms.reversed(), afterFormingAccesses: true)
    }

    assert(currentFunction.type(of: result) == expected)
    return result
  }

  /// If `w` is an type or term application, returns `(f, ts, xs)` where `f` is the abstraction
  /// being applied while `ts` and `xs` contain the types and term parameters, respectively;
  /// otherwise, returns `(w, [:], [])`.
  ///
  /// Term applications are represented in curried form. A call to a generic term abstraction `f`
  /// taking two term parameters is encoded as `(f(a0))(a1)`. This method "decomposes" such an
  /// encoding, returning term arguments in an array.
  ///
  /// The expression of the abstraction being applied is always returned unapplied, even if it is
  /// a nullary conformance declaration. In this case, it should be applied to an empty argument
  /// list before it can be used as an instance of `w.type`.
  private mutating func _emit(
    decompose w: WitnessExpression
  ) -> (WitnessExpression, TypeArguments, [IRValue]) {
    var expression = w
    var types: TypeArguments = [:]
    var terms: [IRValue] = []

    // Starting from `w` as a root, the loop walks the expression to gather arguments until an
    // abstraction is reached. Type arguments are not merged. If `w` is a type application of
    // another type application (e.g., `f<a><b>`), then the latter will be returned as the first
    // component of this function's result.

    while true {
      switch expression.value {
      case .nested(let f):
        expression = f

      case .termApplication(let f, let x):
        expression = f
        terms.append(_emit(witness: x))

      case .typeApplication(let f, let a) where types.isEmpty:
        expression = f
        types = a

      default:
        return (expression, types, terms.reversed())
      }
    }
  }

  /// Forms an access on each of the lvalues in `arguments`, which are the arguments passed to the
  /// function `f` that has type `t`.
  ///
  /// `f` may have `auto` parameters iff it refers to a bundle. In this case, the effect of the
  /// variants that may be eventually selected during bundle reification will be used when forming
  /// an access for an `auto` parameter.
  private mutating func _emitArgumentAccesses(
    _ arguments: inout [IRValue], toApplyOrProject f: IRValue, typed t: Arrow.ID
  ) {
    let effectsForAuto = if case .bundle(_, _, let k) = f { k } else { AccessEffectSet() }
    let parameters = program.types[t].inputs
    for i in 0 ..< arguments.count {
      let k = AccessEffectSet(parameters[i].access, unlessAuto: effectsForAuto)
      arguments[i] = _access(k, from: arguments[i])
    }
  }

  /// Generates IR for calling `Builtin.trap`.
  internal mutating func _emitTrap() {
    let t = BuiltinFunction.trap.type(uniquingTypesWith: &program.types)
    let u = program.types.castUnchecked(t, to: Arrow.self)
    _ = _apply_builtin(.trap, ofType: u, to: [])
  }

  /// Calls `f(arguments...)` where `f` is a builtin function of type `t`
  /// other than `assume_[un]initialized`.
  ///
  /// - Note: Calls to `Builtin.assume_[un]initialized` are lowered directly to `assume_state`
  ///   instructions rather than function applications.
  private mutating func _emitApply(
    builtin f: BuiltinFunction, ofType t: Arrow.ID,
    to arguments: [LabeledExpression],
  ) -> IRValue {
    let xs = zip(program.types[t].inputs, arguments).map { (p, a) in
      let x0 = lowered(lvalue: a.value)
      return _access([p.access], from: x0)
    }
    return _apply_builtin(f, ofType: t, to: xs)
  }

  /// Generates IR applying the implementation of `requirement` referred to in `table`, which is a
  /// conformance witness, to `arguments` and writing the result to `result`.
  private mutating func _emitApply(
    requirement: DeclarationIdentity, implementedIn table: IRValue,
    to arguments: [IRValue], writingResultTo result: IRValue
  ) {
    let interface = program.withTyper(typing: module) { (tp) in
      tp.typeOfInterface(presenting: requirement)
    }

    let x0 = _implementation(requirement, in: table, as: interface.erased)
    let x1 = _access([.let], from: x0)
    _apply(x1, Array(table, prependedTo: arguments), into: result, argumentAccesses: .formAndClose)
    _end(IRAccess.self, openedBy: x1)
  }

  /// Generates IR for defining a place projecting `source` as a place of type `target` with
  /// capability `access`.
  ///
  /// The result if an `access` if `target` is the type of `source`. Otherwise, the result is a
  /// `place_cast`, implying that `target` is layout-compatible with the type of `source`. In both
  /// cases, the result defines a region in which `source` is unavailable unless `access` is `let`.
  internal mutating func _emitCast(
    _ source: IRValue, to access: AccessEffect, _ target: AnyTypeIdentity
  ) -> IRValue {
    if target[.hasGenericParameter] {
      return _place_cast(source, as: access, target)
    } else {
      assert(target == currentFunction.type(of: source))
      return _access([access], from: source)
    }
  }

  /// Generates IR for storing `source` into `target`.
  internal mutating func _emitInitialize(_ target: IRValue, with source: IRValue) {
    let x0 = _access([.set], from: target)
    _store(source, to: x0)
    _end(IRAccess.self, openedBy: x0)
  }

  /// Generates IR initializing `target` with an instance of the enum case declared by `d`.
  private mutating func _emitInitialize(
    _ target: IRValue, withConstantCase d: EnumCaseDeclaration.ID
  ) {
    assert(program[d].parameters.isEmpty)
    let x0 = _case(d, of: target)
    _assume_state(x0, initialized: true)
  }

  /// Generates IR deinitializing `s` and returns `true` iff `s` is deinitializable; otherwise,
  /// inserts a trap and returns `false`.
  ///
  /// This method deinitializes values in one of two ways, thereafter referred to as "whole" and
  /// "memberwise" deinitialization. The former applies the implementation of `deinit` defined by
  /// the whole's conformance to `Hylo.Deinitializable`. The latter consists of deinitializing each
  /// part of the whole individually. It applies only if `s` is instance of a structural type or if
  /// `s` is instance of a struct or enum and this method is used to deinitialize it implicitly at
  /// the end of a custom deinitializer. The following illustrates:
  ///
  ///     struct S is Deinitializable {
  ///       var x: T[]
  ///       fun deinit() sink { print("Au revoir!") }
  ///     }
  ///
  /// In the above example, the compiler will call `_emitDeinitialize(_:)` while processing the IR
  /// of the custom deinitializer, which will insert memberwise deinitialization.
  ///
  /// This method returns `true` iff `s` could be deinitialized, in which case `s` is fully
  /// fully deinitialized immediately after the last instruction inserted. Otherwise, the method
  /// inserts a trap and returns `false`. In either case, all generated IR is refined and the
  /// control-flow graph of the function is not modified.
  @discardableResult
  internal mutating func _emitDeinitialize(_ s: IRValue) -> Bool {
    _emitDeinitialize(.init(s, instanceOf: currentFunction.type(of: s)))
  }

  /// Generates IR deinitializing `s` and returns `true` iff `s` is deinitializable; otherwise,
  /// inserts a trap and returns `false`.
  ///
  /// This method implements the specification of `_emitDeinitialize(_:)`, using `t` to determine
  /// whether it should apply membewise initialization or find an instance of `Deinitializable`.
  @discardableResult
  private mutating func _emitDeinitialize(_ s: TypedIRValue<AnyTypeIdentity>) -> Bool {
    if let u = program.types.cast(s.type, to: Tuple.self) {
      return _emitDeinitializeParts(.init(s.value, instanceOf: u))
    } else {
      return _emitDeinitializeWhole(s)
    }
  }

  /// Generates IR deinitializing `s`, and returns `true` iff `s` is deinitializable; otherwise,
  /// inserts a trap and returns `false`.
  ///
  /// This method implements parts of `_emitDeinitialize(_:)`, covering whole deinitialization.
  private mutating func _emitDeinitializeWhole(_ s: TypedIRValue<AnyTypeIdentity>) -> Bool {
    if let table = builtinTupleConformanceArgument(witnessing: s.type, is: .deinitializable) {
      _emitDeinitializeWhole(s, usingNonTrivialConformance: table)
      return true
    }

    switch witnessOfDeinitializable(for: s.type) {
    case .none:
      _emitTrap()
      return false

    case .trivial:
      _assume_state(s.value, initialized: false)
      return true

    case .nontrivial(let w):
      return _emitDeinitializeWhole(s, usingNonTrivialConformance: w)
    }
  }

  /// Generates IR deinitializing `s` using the conformance `w` and returns `true` iff `w` the
  /// result does not trigger infinite recursion; otherwise, inserts a trap and returns `false`.
  ///
  /// This method may be called while generating IR for an implementation `deinit(:)`. To avoid
  /// infinite recursion, the deinitialization of structs, enums, and structural types is done
  /// through memberwise deinitialization when `w` refers to a conformance declaration.
  private mutating func _emitDeinitializeWhole(
    _ s: TypedIRValue<AnyTypeIdentity>, usingNonTrivialConformance w: WitnessExpression
  ) -> Bool {
    let requirement = program.standardLibraryDeclaration(.deinitializableDeinit)

    // Is `w` referring to a conformance declaration?
    let d = program.declaration(maybeReferredToBy: w.value)
    if let conformance = program.flatCast(d?.target, to: ConformanceDeclaration.self) {
      let implementation = program
        .implementations(definedBy: conformance)
        .member(implementing: requirement)

      // Check whether we're applying the function being lowered recursively, which may happen if
      // `s` is the receiver of a function implementing `Deinitializable.deinit` for the witness
      // that's been resolved.
      if let i = implementation?.target, currentFunction.name.isLoweredForm(of: i) {
        // Use memberwise deinitialization for structs and enums, so that one can write a custom
        // deinitializer that does not have to explicitly consume its receiver. In other cases,
        // complain about infinite recursion.
        let (x, _) = program.types.seenAsBaseTypeApplication(s.type)
        if program.declaration(whereStructOrEnum: x) == nil {
          let m = """
            implicit deinitialization of instances of '\(program.show(s.type))' causes infinite \
            recursion in this context
            """
          _report(.error, m)
          _emitTrap()
          return false
        } else {
          _emitDeinitializeWhole(structOrEnum: s.value, applyingDeinitializerSynthesizedFor: w)
          return true
        }
      }

      // If the implementation is defined in the conformance declaration or in the declaration of
      // the conforming type, we can apply it directly without constructing a witness table.
      if case .some(.direct(let i)) = implementation {
        let o = _alloca(.void)
        let f = loweredCallee(referringTo: i, boundTo: nil, appliedBy: nil, writingResultTo: o)

        // If the implementation is in the conformance declaration, then it should be applied with
        // the same arguments passed to the witness. Otherwise, its type arguments are defined by
        // the expression of the conforming type.
        let ts: TypeArguments
        let xs: [IRValue]
        if program.isContained(i, in: .init(node: conformance)) {
          (_, ts, xs) = _emit(decompose: w)
        } else {
          ts = argumentsFromConformanceWitness(w.type)
          xs = []
        }

        let ys = xs + Array(s.value, prependedTo: f.arguments)
        let g = _type_apply(f.value, to: ts)
        _apply(g, ys, into: f.result, argumentAccesses: .formAndClose)
        return true
      }
    }

    // We got here if we are unable to perform static dispatch, meaning that we have to get the
    // deinitializer's implementation through a witness table.
    let (table, xs) = _recordingInsertions({ $0._emit(witness: w) })
    _emitDeinitializeWhole(s, usingNonTrivialConformance: table)
    insertionContext.function!.closeOpenEndedRegions(in: xs)
    return true
  }

  /// Generates IR deinitializing `s` using the conformance `w`.
  private mutating func _emitDeinitializeWhole(
    _ s: TypedIRValue<AnyTypeIdentity>, usingNonTrivialConformance w: IRValue
  ) {
    let requirement = program.standardLibraryDeclaration(.deinitializableDeinit)
    let interface = program.withTyper(typing: module) { (tp) in
      tp.typeOfInterface(presenting: requirement)
    }

    let x0 = _implementation(requirement, in: w, as: interface)
    let x1 = _access([.let], from: x0)
    let x2 = _alloca(.void)
    _apply(x1, [w, s.value], into: x2, argumentAccesses: .formAndClose)
    _end(IRAccess.self, openedBy: x1)
  }

  /// Generates IR deinitializing `s`, applying a synthesized memberwise deinitializer associated
  /// with the conformance witnessed by `w`.
  ///
  /// This method is used to insert deinitialization in user-defined implementations of `deinit(:)`
  /// that do not deinitialize their receiver explicitly. It generates IR that applies a synthetic
  /// memberwise deinitializer uniquely identified by `w`'s type arguments.
  private mutating func _emitDeinitializeWhole(
    structOrEnum s: IRValue,
    applyingDeinitializerSynthesizedFor w: WitnessExpression
  ) {
    assert(s.parameter != nil)
    let requirement = program.standardLibraryDeclaration(.deinitializableDeinit)

    // The type of the witness has the form `Deinitializable<T>`.
    let witness = program.types.dealiased(w.type)
    let witnessArguments = program.types.select(witness, \TypeApplication.arguments)!
    let name = IRFunction.Name.synthesized(requirement, witnessArguments)

    // The signature of the synthesized deinitializer the same as that of the current function.
    let current = insertionContext.function!
    let deinitializer = program[module].ir.addFunction(
      IRFunction(name: name, anchor: currentAnchor, signature: current.signature))
    modify(&program[module].ir[deinitializer]) { (f) in
      for (i, p) in current.signature.termParameters.enumerated() {
        if let d = p.declaration { f.associate(d, with: .parameter(i)) }
      }
    }

    // The synthesized deinitializer is generic if `s` is an instance of a generic type. In this
    // case, the type of `s` must be an application of a struct or enum constructor and we can
    // reuse its arguments to instantiate the deinitializer.
    let us = program.types.select(witnessArguments.values[0], \TypeApplication.arguments) ?? [:]
    implementSynthesizedDeinitializer(deinitializer, deinitializing: s, instantiatedWith: us)
    let f = functionReference(to: deinitializer)
    let g = _type_apply(f, to: .init(mapping: current.signature.typeParameters, to: \.erased))

    // Forward the arguments of the current function.
    let xs = (0 ..< current.signature.termParameters.count).map(IRValue.parameter(_:))
    _apply(g, xs.dropLast(), into: xs.last!, argumentAccesses: .formAndClose)
  }

  /// Generates IR deinitializing `s` and returns `true` iff each part of `s` is deinitializable;
  /// otherwise, inserts a trap and returns `false`.
  ///
  /// This method implements part of `_emitDeinitialize(_:)`, covering memberwise deinitialization
  /// for instances of tuples.
  private mutating func _emitDeinitializeParts(_ s: TypedIRValue<Tuple.ID>) -> Bool {
    // Deinitialize each element individually.
    for (i, m) in program.types[s.type].enumerated() {
      let part = _subfield(s.value, at: [i])
      if !_emitDeinitialize(.init(part, instanceOf: m)) { return false }
    }

    // Mark the whole deinitialized if it contains no element.
    if program.types[s.type].isEmpty {
      _assume_state(s.value, initialized: false)
    }

    return true
  }

  /// Generates IR deinitializing each individual part of `s`, which is instance of a type that has
  /// been instantiated with `a`.
  ///
  /// This method and its overloads generate the definition of a memberwise deinitializer. `s` is
  /// the value being deinitialized, which is instance of a structural type or a struct/enum whose
  /// definition is visible from the module being lowered (i.e., not behind a resilience boundary).
  /// `a` contains the type arguments passed to the parameters of the deinitializer being defined.
  private mutating func _emitDeinitializeMemberwise(
    _ s: IRValue, instantiatedWith a: TypeArguments
  ) {
    let u = program.types.substitute(a, in: currentFunction.type(of: s))
    let receiver = _place_cast(s, as: .sink, u)

    // If `s` is a tuple, then we should deinitialize its parts.
    if let v = program.types.cast(u, to: Tuple.self) {
      _ = _emitDeinitializeParts(.init(receiver, instanceOf: v))
    } else if case .trivial = witnessOfDeinitializable(for: u) {
      _assume_state(s, initialized: false)
    } else if let d = program.declaration(whereStructOrEnum: u) {
      _emitDeinitializeMemberwise(receiver, instanceOf: d)
    } else {
      unimplemented(
        "synthetic implementation of 'Deinitializable.deinit(:)' for '\(program.show(u))'")
    }

    _assume_state(currentFunction.returnRegister!, initialized: true)
  }

  /// Generates IR deinitializing each individual part of `s`, which is an instance of the type
  /// declared by `d`.
  private mutating func _emitDeinitializeMemberwise(
    _ s: IRValue, instanceOf d: DeclarationIdentity
  ) {
    let t = currentFunction.type(of: s)
    let (_, a) = program.types.seenAsBaseTypeApplication(t)

    switch program.tag(of: d) {
    case StructDeclaration.self:
      _emitDeinitializeMemberwise(
        s, instanceOf: program.castUnchecked(d, to: StructDeclaration.self),
        instantiatedWith: a)

    case EnumDeclaration.self:
      _emitDeinitializeMemberwise(
        s, instanceOf: program.castUnchecked(d, to: EnumDeclaration.self),
        instantiatedWith: a)

    default:
      program.unexpected(d)
    }
  }

  /// Generates IR deinitializing each individual part of `s`, which is an instance of the type
  /// declared by `d` whose type parameters are assigned in `a`.
  private mutating func _emitDeinitializeMemberwise(
    _ s: IRValue, instanceOf d: StructDeclaration.ID, instantiatedWith a: TypeArguments
  ) {
    var properties: [AnyTypeIdentity] = []
    program.forEachStoredProperty(of: d) { (m, _) in
      let t = program.dealiasedType(assignedTo: m, assuming: RemoteType.self)
      let u = program.types.substitute(a, in: program.types[t].projectee)
      properties.append(program.types.dealiased(u))
    }

    let t = program.types.demand(Tuple(properties))
    let x = _place_cast(s, as: .sink, t)
    _ = _emitDeinitializeParts(.init(x, instanceOf: t))
  }

  /// Generates IR deinitializing each individual part of `s`, which is an instance of the type
  /// declared by `d` whose type parameters are assigned in `a`.
  private mutating func _emitDeinitializeMemberwise(
    _ s: IRValue, instanceOf d: EnumDeclaration.ID, instantiatedWith a: TypeArguments
  ) {
    assert(program[d].representation == nil)
    let cases = Array(program.collect(EnumCaseDeclaration.self, in: program[d].members))
    let successors = cases.map({ _ in _addBlock() })
    let end = _addBlock()

    let tag = _enum_tag(s)
    _switch(on: tag, to: successors)
    for i in successors.indices {
      insertionContext.point = .end(of: successors[i])
      let t = program.withTyper(typing: module, { (tp) in tp.underlyingType(of: cases[i]) })
      let u = program.types.substitute(a, in: t)
      let x = _case(cases[i], of: s)
      let y = _place_cast(x, as: .sink, u)
      _emitDeinitialize(.init(y, instanceOf: u))
      _br(end)
    }

    insertionContext.point = .end(of: end)
  }

  /// Generates IR move-initializing or move-assigning `target` with `source`.
  ///
  /// `source` computes the address of some value and `target` computes the address of some storage
  /// capable of holding that value without any conversion.
  ///
  /// The value of `semantics` defines the type of move to emit:
  /// - `[.set]` emits move-initialization, assuming `target` is uninitialized.
  /// - `[.inout]` emits move-assignment, assuming `target` is initialized.
  /// - `[.inout, .set]` emits a `move` instruction that is desugared to during definite state
  ///   analysis by move-assignment if `target` is initialized or move-initialization otherwise.
  ///
  /// If the value in `source` is instance of a machine type, it is copied byte for byte into
  /// `target`. Otherwise, the value is moved using the conformance of its type to `Hylo.Movable`.
  /// An error is reported at the current anchor if no such conformance can be resolved in the
  /// scope of that anchor and a call to `Builtin.trap` is generated.
  internal mutating func _emitMove(
    _ semantics: AccessEffectSet, _ source: IRValue, to target: IRValue
  ) {
    if let k = semantics.uniqueElement {
      _emitMove(k, source, to: target)
    } else {
      assert(semantics == [.set, .inout])
      _move(source, to: target)
    }
  }

  /// Generates IR move-initializing or move-assigning `target` with `source`.
  ///
  /// `source` computes the address of some value instance and `target` computes the address of
  /// some storage capable of holding that value without any conversion.
  ///
  /// The value of `semantics` defines the type of move to emit:
  /// - `.set` emits move-initialization, assuming `target` is uninitialized.
  /// - `.inout` emits move-assignment, assuming `target` is initialized.
  ///
  /// If the value in `source` is instance of a machine type, it is copied byte for byte into
  /// `target`. Otherwise, the value is moved using the conformance of its type to `Hylo.Movable`.
  /// An error is reported at the current anchor if no such conformance can be resolved in the
  /// scope of that anchor and a call to `Builtin.trap` is generated.
  private mutating func _emitMove(
    _ semantics: AccessEffect, _ source: IRValue, to target: IRValue
  ) {
    assert((semantics == .set) || (semantics == .inout))
    assert(currentFunction.isPlace(source))
    assert(currentFunction.isPlace(target))

    let sourceType = currentFunction.type(of: source)

    // Machine types are always copied.
    if program.types.tag(of: sourceType) == MachineType.self {
      _emitMoveBuiltin(source, to: target)
      return
    }

    // Other types require a conformance to `Hylo.Movable`.
    guard let w = conformanceWitness(of: sourceType, is: .movable) else {
      _emitTrap()
      return
    }

    // Does the conformance have any operational semantics.
    if program.isTransitivelySyntheticConformance(w) {
      let x0 = _access([.sink], from: source)
      let x1 = _access([.set], from: target)
      _memory_copy(x0, to: x1)
      _end(IRAccess.self, openedBy: x1)
      _end(IRAccess.self, openedBy: x0)
      return
    }

    let requirement = program.movableTakeValue(access: semantics)
    let table = _emit(witness: w)
    let interface = program.withTyper(typing: module) { (tp) in
      tp.typeOfInterface(presenting: requirement)
    }

    let x0 = _implementation(requirement, in: table, as: interface.erased)
    let x1 = _access([.let], from: x0)
    let x2 = _alloca(.void)
    _apply(x1, [table, target, source], into: x2, argumentAccesses: .formAndClose)
    _end(IRAccess.self, openedBy: x1)
  }

  /// Generates IR move-initializing or move-assigning `target` with `source`, which is an instance
  /// of a built-in machine type.
  ///
  /// The value of `semantics` defines the type of move to emit:
  /// - `.set` emits move-initialization, assuming `target` is uninitialized.
  /// - `.inout` emits move-assignment, assuming `target` is initialized.
  private mutating func _emitMoveBuiltin(_ source: IRValue, to target: IRValue) {
    let x0 = _access([.set], from: target)
    let x1 = _access([.sink], from: source)
    let x2 = _load(x1)
    _store(x2, to: x0)
    _end(IRAccess.self, openedBy: x1)
    _end(IRAccess.self, openedBy: x0)
  }

  /// Generates IR move-initializing or move-assigning each individual part of `target` with the
  /// corresponding part of `source`.
  ///
  /// The semantics of this method are the same as that of `_emitMove`.
  private mutating func _emitMoveParts(
    _ semantics: AccessEffect, _ source: TypedIRValue<Tuple.ID>, to target: IRValue
  ) {
    unimplemented(
      if: !program.types[source.type].isEmpty,
      "synthetic implementation of 'Movable.take_value(:)' for '\(program.show(source.type))'")
    _emitMoveEmpty(semantics, source.value, to: target)
  }

  /// Generates IR move-initializing or move-assigning each individual part of `target` with the
  /// corresponding part of `source`, which is an instance of type declared by `d`, whose type
  /// parameters are assigned in `a`.
  ///
  /// The value of `semantics` defines the type of move to emit:
  /// - `.set` emits move-initialization, assuming `target` is uninitialized.
  /// - `.inout` emits move-assignment, assuming `target` is initialized.
  private mutating func _emitMoveParts(
    _ semantics: AccessEffect, _ source: IRValue, to target: IRValue,
    instanceOf d: StructDeclaration.ID, instantiatedWith a: TypeArguments
  ) {
    var isEmpty = true
    program.forEachStoredProperty(of: d) { (m, _) in
      let t = program.dealiasedType(assignedTo: m, assuming: RemoteType.self)
      let u = program.types.substitute(a, in: program.types[t].projectee)
      let s = _property(DeclarationIdentity(m), of: source, as: u)
      let d = _property(DeclarationIdentity(m), of: target, as: u)
      _move(s, to: d)
      isEmpty = false
    }

    if isEmpty {
      _emitMoveEmpty(semantics, source, to: target)
    }
  }

  /// Generates IR move-initializing or move-assigning `source` with `target`, which is an instance
  /// of zero-sized type.
  ///
  /// The value of `semantics` defines the type of move to emit:
  /// - `.set` emits move-initialization, assuming `target` is uninitialized.
  /// - `.inout` emits move-assignment, assuming `target` is initialized.
  private mutating func _emitMoveEmpty(
    _ semantics: AccessEffect, _ source: IRValue, to target: IRValue
  ) {
    // The source is deinitialized.
    _assume_state(source, initialized: false)

    // The target is initialized if it was not already.
    if semantics == .set {
      _assume_state(target, initialized: true)
    }
  }

  /// Generates IR copying each individual part of `source` to its corresponding place in `target`.
  private mutating func _emitCopyParts(
    _ source: TypedIRValue<Tuple.ID>, to target: IRValue
  ) {
    unimplemented(
      if: !program.types[source.type].isEmpty,
      "synthetic implementation of 'Copyable.copy(:)' for '\(program.show(source.type))'")
    _assume_state(target, initialized: true)
  }

  /// Generates IR copying each part of `source` to its corresponding place in `target`, which is
  /// an instance of the type declared by `d`, whose type parameters are assigned in `a`.
  private mutating func _emitCopyParts(
    _ source: IRValue, to target: IRValue, instanceOf d: StructDeclaration.ID,
    instantiatedWith a: TypeArguments
  ) {
    var isEmpty = true
    program.forEachStoredProperty(of: d) { (member, _) in
      isEmpty = false
      let t = program.dealiasedType(assignedTo: member, assuming: RemoteType.self)
      let u = program.types.substitute(a, in: program.types[t].projectee)

      // Require a conformance to `Hylo.Copyable`.
      guard let w = conformanceWitness(of: u, is: .copyable) else {
        _emitTrap()
        return
      }

      let xs = _property(.init(member), of: source, as: u)
      let xt = _property(.init(member), of: target, as: u)

      // Is the source trivially copyable?
      if program.isTransitivelySyntheticConformance(w) {
        let x0 = _access([.let], from: xs)
        let x1 = _access([.set], from: xt)
        _memory_copy(x0, to: x1)
        _end(IRAccess.self, openedBy: x1)
        _end(IRAccess.self, openedBy: x0)
        return
      }

      let requirement = program.standardLibraryDeclaration(.copyableCopy)
      let table = _emit(witness: w)
      let interface = program.withTyper(typing: module, { (tp) in
        tp.typeOfInterface(presenting: requirement)
      })

      let f = _implementation(requirement, in: table, as: interface)
      let i = _access([.let], from: f)
      _apply(i, [table, xs], into: xt, argumentAccesses: .formAndClose)
      _end(IRAccess.self, openedBy: i)
    }

    if isEmpty {
      _assume_state(target, initialized: true)
    }
  }

  /// Generates IR for accessing a witness of the type expressed by `e`.
  ///
  /// - Requires: The evaluation of `e` has no side effects.
  private mutating func _emitAccessTypeWitness(expressedBy e: ExpressionIdentity) -> IRValue {
    var empty: [AnyTypeIdentity: IRValue] = [:]
    let t = program.dealiasedType(assignedTo: e, assuming: Metatype.self)
    return _emitAccessTypeWitness(program.types[t].inhabitant, reusing: &empty)
  }

  /// Generates IR for accessing a witness of `t`.
  ///
  /// Instructions for allocating and initializing storage for new witnesses are emitted in the
  /// entry of the current function whereas the return value is always an access emitted at the
  /// current insertion point.
  ///
  /// - Requires: `t` is dealiased.
  private mutating func _emitAccessTypeWitness(_ t: AnyTypeIdentity) -> IRValue {
    var empty: [AnyTypeIdentity: IRValue] = [:]
    return _emitAccessTypeWitness(t, reusing: &empty)
  }

  /// Generates IR for accessing a witness of `t`, using `witnesses` as a cache.
  ///
  /// `witnesses` is a table mapping a type to a place containing a corresponding witness. It is
  /// updated whenever generating a witness for `t` requires new IR. Instructions for allocating
  /// and initializing storage for new witnesses are emitted in the entry of the current function
  /// whereas the return value is always an access emitted at the current insertion point.
  ///
  /// - Requires: `t` is dealiased.
  internal mutating func _emitAccessTypeWitness(
    _ t: AnyTypeIdentity, reusing witnesses: inout [AnyTypeIdentity: IRValue]
  ) -> IRValue {
    // Trivial if the witness is already available.
    if let a = witnesses[t] {
      return _access([.let], from: a)
    }

    // Instructions for allocating/initializing the witness are emitted in the entry.
    var p: InsertionPoint? = .some(.start(of: currentFunction.entry!, in: currentFunction))
    swap(&insertionContext.point, &p)

    let ps = program.types.parameters(freeIn: t)
    var newWitness: IRValue

    // If `t` is closed, then we can just use a constant value.
    if ps.isEmpty {
      let g = demandGlobalTypeWitness(t)
      newWitness = _global_access(g)
    }

    // If `t` is a generic type parameter, then we'll get its witness after deploymorphization.
    else if program.types.tag(of: t) == GenericParameter.self {
      newWitness = _type_witness(t)
    }

    // Otherwise, we have to construct a new type witness.
    else {
      let u = program.types.constructor(binding: ps, in: t)
      let v = ps.map({ (p) in _emitAccessTypeWitness(p.erased, reusing: &witnesses) })
      newWitness = _type_witness(u, v)
    }

    witnesses[t.erased] = newWitness
    swap(&insertionContext.point, &p)
    return _access([.let], from: newWitness)
  }

  /// Generates IR for accessing a witness of each argument in `a`, using `witnesses` as a cache.
  ///
  /// `witnesses` is a table mapping a type to a place containing a corresponding witness. It is
  /// updated whenever generating a witness for `t` requires new IR. Instructions for allocating
  /// and initializing storage for new witnesses are emitted in the entry of the current function
  /// whereas the return value is always an access emitted at the current insertion point.
  internal mutating func _emitAccessTypeWitnesses(
    _ a: TypeArguments, reusing witnesses: inout [AnyTypeIdentity: IRValue]
  ) -> [IRValue] {
    a.values.map { (t) in
      let u = program.types.dealiased(t)
      return _emitAccessTypeWitness(u, reusing: &witnesses)
    }
  }

  /// Information necessary to emit the deinitialization of an instance.
  private enum DeinitializableWitness {

    /// Deinitialization has no operational semantics.
    ///
    /// Instances of trivially deinitializable types do not own references to external resources
    /// and can thus be marked deinitialized without performing any operation at run-time.
    case trivial

    /// Deinitialization should be lowered using the conformance witness in the payload.
    case nontrivial(WitnessExpression)

    /// Deinitialization is not possible.
    case none

  }

  /// Returns a witness of the conformance of `t` to `Hylo.Deinitializable`, if any.
  private mutating func witnessOfDeinitializable(
    for t: AnyTypeIdentity
  ) -> DeinitializableWitness {
    switch program.types.tag(of: t) {
    case MachineType.self:
      return .trivial
    case Metatype.self:
      return .trivial
    case _ where program.types.seenAsTraitApplication(t) != nil:
      return .trivial
    default:
      if let w = conformanceWitness(of: t, is: .deinitializable) {
        return program.isTransitivelySyntheticConformance(w) ? .trivial : .nontrivial(w)
      } else {
        return .none
      }
    }
  }

  /// Returns a witness of the conformance of `t` to `p`, if any.
  ///
  /// The conformance is looked up in the scope associated with the current anchor. If no witness
  /// could be resolved, a diagnostic is reported and the result if `nil`.
  private mutating func conformanceWitness(
    of t: AnyTypeIdentity, is p: Program.StandardLibraryEntity
  ) -> WitnessExpression? {
    let goal = program.typeOfWitness(of: t, is: p)
    let scopeOfUse = insertionContext.anchor!.scope
    let candidates = program.withTyper(typing: module) { (tp) in
      tp.summon(goal, in: scopeOfUse)
    }

    // Fail if there isn't a unique candidate.
    if let pick = candidates.uniqueElement {
      return pick.witness
    } else {
      let s = program.span(currentAnchor)
      report(program.noUniqueGivenInstance(of: goal, found: candidates, at: s))
      return nil
    }
  }

  /// Returns a reference to `f`.
  internal mutating func functionReference(to f: IRFunction.ID) -> IRValue {
    let d = program[module].ir[f]
    return .function(d.name, program.types.demand(d.signature))
  }

  /// Returns the type arguments defined in the type of `q`, which occurs as qualification for a
  /// reference to a static member, and that can serve to instantiate `v`.
  ///
  /// If `v` is instance of a universal type `T` and the type of `q` is a type application, then
  /// the result is a map from each type parameter of `T` having a corresponding argument in the
  /// type of `q`. Consider the following to illustrate:
  ///
  ///     struct S<T> { static fun f<U>() {} }
  ///     let x = S<A>.f<B>()
  ///
  /// The lowered form of `f` accepts two type parameters. The expression `S<A>.f<U>` denotes a use
  /// of this function. `argumentsFromQualification(_:instantiating:)` extracts the first type
  /// arguments from the type of `S<A>`.
  private mutating func argumentsFromQualification(
    _ q: ExpressionIdentity, instantiating v: IRValue
  ) -> TypeArguments {
    guard
      let t = currentFunction.result(of: v),
      let u = program.types.cast(t.type, to: UniversalType.self)
    else { return [:] }

    let x = program.type(assignedTo: q)
    let y = program.types.dealiased(x)
    if let a = program.types.select(y, \Metatype.inhabitant, as: TypeApplication.self) {
      var result = TypeArguments()
      for p in program.types[u].parameters {
        if let v = program.types[a].arguments[p] { result[p] = v } else { break }
      }
      return result
    } else {
      return [:]
    }
  }

  /// Returns the type arguments of the type whose a conformance to some trait is witnessed by an
  /// instance of `w`.
  private mutating func argumentsFromConformanceWitness(_ w: AnyTypeIdentity) -> TypeArguments {
    let t = program.types.dealiased(w)
    let u = program.types.seenAsTraitApplication(t)!.arguments.values[0]

    switch program.types.tag(of: u) {
    case AssociatedType.self:
      let a = program.types.castUnchecked(u, to: AssociatedType.self)
      return argumentsFromConformanceWitness(program.types[a].qualification.type)
    case TypeApplication.self:
      let a = program.types.castUnchecked(u, to: TypeApplication.self)
      return program.types[a].arguments
    case GenericParameter.self:
      let a = program.types.castUnchecked(u, to: GenericParameter.self)
      return [a: u]
    default:
      return [:]
    }
  }

  /// Returns the type arguments passed to the implementation `m` satisfying a trait requirement in
  /// in the context of `d`, which declares a witness of type `w`.
  private mutating func argumentsInstantiating(
    implementation m: DeclarationIdentity,
    for d: ConformanceDeclaration.ID, declaring w: AnyTypeIdentity
  ) -> TypeArguments {
    if program.isContained(m, in: .init(node: d)) {
      let ps = accumulatedGenericParameters(visibleFrom: .init(node: d))
      return TypeArguments(mapping: ps, to: \.erased)
    } else {
      return argumentsFromConformanceWitness(w)
    }
  }

  /// Returns generic parameters captured by `s` and the scopes semantically containing `s`.
  private mutating func accumulatedGenericParameters(
    visibleFrom s: ScopeIdentity
  ) -> [GenericParameter.ID] {
    program.withTyper(typing: s.module) { (tp) in
      tp.accumulatedGenericParameters(visibleFrom: s)
    }
  }

}

extension Program {

  /// The term parameters of a callable abstraction.
  fileprivate struct ParametersAndCaptures {

    /// The explicit term parameters of the abstraction.
    let explicit: [ParameterDeclaration.ID]

    /// The term parameters of the abstraction's context clause.
    let usings: [DeclarationIdentity]

    /// The declarations of the symbols occurring free in the abstraction.
    let captures: [DeclarationIdentity]

  }

  /// Returns the term parameters of `d`, which declares a function or variant.
  fileprivate func parametersAndCaptures(
    of d: DeclarationIdentity
  ) -> ParametersAndCaptures {
    switch tag(of: d) {
    case FunctionBundleDeclaration.self:
      return parametersAndCaptures(of: castUnchecked(d, to: FunctionBundleDeclaration.self))
    case FunctionDeclaration.self:
      return parametersAndCaptures(of: castUnchecked(d, to: FunctionDeclaration.self))
    case VariantDeclaration.self:
      return parametersAndCaptures(of: parent(containing: d, as: FunctionBundleDeclaration.self)!)
    default:
      unexpected(d)
    }
  }

  /// Returns the term parameters of `d`.
  fileprivate func parametersAndCaptures<T: RoutineDeclaration>(
    of d: T.ID
  ) -> ParametersAndCaptures {
    // If `d` is declared in an extension, then it accepts the using parameters of that extension.
    var usings = extensionContaining(d).map({ (x) in self[x].contextParameters.usings }) ?? []
    usings.append(contentsOf: self[d].contextParameters.usings)
    return .init(explicit: self[d].parameters, usings: usings, captures: [])
  }

  /// Returns `true` iff `e` is referring to a type declaration.
  fileprivate func isTypeDeclarationReference(_ e: ExpressionIdentity) -> Bool {
    if let d = declaration(maybeReferredToBy: e)?.target {
      return isTypeDeclaration(d)
    } else {
      return false
    }
  }

  /// Returns `true` iff `e` is referring to a memberwise initializer.
  fileprivate func isMemberwiseInitializerReference(_ e: ExpressionIdentity) -> Bool {
    if let d = declaration(maybeReferredToBy: e)?.target {
      return isMemberwiseInitializer(d)
    } else {
      return false
    }
  }

  /// Returns `true` iff the callee of `e` is used mutably.
  ///
  /// A callee is used mutably if it is bound to a receiver that is modified by the call and/or if
  /// it refers to a mutating variant in a bundle.
  fileprivate mutating func isUsedMutably(calleeOf e: Call.ID) -> Bool {
    // The answer is trivial if `e`'s callee is marked for mutation.
    if isMarkedForMutation(self[e].callee) { return true }

    // Otherwise, check if `e` is mutating an `auto` parameter of a bundle.
    let t = types.head(self.type(assignedTo: self[e].callee))
    let u = types.dealiased(t)
    if let b = types.select(u, \Bundle.shape) {
      return zip(types[b].inputs, self[e].arguments).contains { (p, a) in
        isMarkedForMutation(a.value) && (p.access == .auto)
      }
    } else {
      return false
    }
  }

}

/// An IR value together with its type.
///
/// This struct serves as a helper to bundle related arguments. Let `s` be an instance and `f` a
/// function in which `v` is defined, then `f.result(of: s.value).type == s.type`.
fileprivate struct TypedIRValue<T: TypeIdentity> {

  /// The value.
  fileprivate let value: IRValue

  /// The type of which `value` is an instance.
  fileprivate let type: T

  /// Creates an instance with the given properties.
  ///
  /// - Requires: `t` is dealiased.
  fileprivate init(_ v: IRValue, instanceOf t: T) {
    assert(!t.erased[.hasAliases])
    self.value = v
    self.type = t
  }

}

/// Indicates an invalid IR operand.
fileprivate func badOperand(file: StaticString = #file, line: UInt = #line) -> Never {
  preconditionFailure("bad operand", file: file, line: line)
}
