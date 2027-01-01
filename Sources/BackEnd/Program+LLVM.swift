import BigInt
import FrontEnd
import OrderedCollections
import StableCollections
import SwiftyLLVM
import Utilities

/// A Hylo module.
internal typealias HyloModule = FrontEnd.Module

/// A SwiftyLLVM module.
internal typealias LLVMModule = SwiftyLLVM.Module

/// A reference to a type in LLVM IR.
internal typealias LLVMType = SwiftyLLVM.AnyType.UnsafeReference

/// A reference to a value in LLVM IR.
internal typealias LLVMValue = SwiftyLLVM.AnyValue.UnsafeReference

extension Program {

  // Most methods in this extension accept a `XXXGenerationContext`, which represents the state
  // of the code generation algorithm, threaded to each sub-operation. This parameter is usually
  // named `ctx` and its documentation is typically omitted for concision.

  /// Compiles the IR of `m` for target `t`.
  ///
  /// - Requires: `m` has been lowered and all required passes have been run.
  public mutating func compileToLLVM(
    _ m: FrontEnd.Module.ID, target t: consuming TargetMachine
  ) throws -> SwiftyLLVM.Module {
    let product = SwiftyLLVM.Module(self[m].name, targetMachine: t)
    var context = ModuleGenerationContext(compiling: m, into: product)

    for f in self[m].ir.functions.values.indices {
      incorporate(f, in: &context)
    }

    return context.release()
  }

  /// Returns the name of the global corresponding to `g` in LLVM IR.
  ///
  /// The result is the mangled name of `g` unless its declaration has been annotated to specify a
  /// particular name (e.g., `@extern`).
  private func llvmName(global g: IRGlobal.Name) -> String {
    if case .lowered(let d) = g, let n = externName(of: .init(d)) {
      return n
    } else {
      return mangled(g)
    }
  }

  /// Returns the name of the function corresponding to `f` in LLVM IR.
  ///
  /// The result is the mangled name of `f` unless its declaration has been annotated to specify a
  /// particular name (e.g., `@extern`).
  private func llvmName(
    function f: IRFunction.ID, in ctx: borrowing ModuleGenerationContext
  ) -> String {
    llvmName(function: self[ctx.hylo].ir[f].name)
  }

  /// Returns the name of the function corresponding to `f` in LLVM IR.
  ///
  /// The result is the mangled name of `f` unless its declaration has been annotated to specify a
  /// particular name (e.g., `@extern`).
  private func llvmName(function f: IRFunction.Name) -> String {
    if case .lowered(let d) = f, let e = externName(of: d) {
      return e
    } else {
      return mangled(f)
    }
  }

  /// Declares `f` and, if necessary, compiles its definition into the LLVM module being built.
  private mutating func incorporate(
    _ f: IRFunction.ID, in ctx: inout ModuleGenerationContext
  ) {
    // Don't compile generic functions.
    guard self[ctx.hylo].ir[f].isMonomorphic else { return }

    // Don't compile functions without a definition, unless `@extern_c_indirect`-annotated.
    guard self[ctx.hylo].ir[f].isDefined else {
      return defineIndirectToHyloThunkIfNeeded(in: f, in: &ctx)
    }

    // Don't re-compile functions.
    guard ctx.compiled.insert(f).inserted else { return }

    // Get the declaraiton of LLVM function corresponding to `f`. It is possible that this function
    // has already been declared if it has been referred to by some code that was compiled first.
    let result = demandFunction(f, in: &ctx)
    incorporate(contentsOf: self[ctx.hylo].ir[f], into: result, in: &ctx)

    // If `f` is the module's entry, define a "main" function that just applies it.
    if isEntry(f, of: ctx.hylo) {
      ctx.llvm.setLinkage(.private, for: result.value)
      defineMain(calling: result, in: &ctx)
    }
  }

  /// Compiles the contents of `ir` into `result`.
  private mutating func incorporate(
    contentsOf ir: IRFunction, into result: FunctionMetadata,
    in ctx: inout ModuleGenerationContext
  ) {
    // Nothing to do for functions having no definition.
    guard let sourceEntry = ir.entry else { return }

    // Initialize the code generation context.
    let region = DominatorTree(function: ir, controlFlow: ir.controlFlow())
    var nested = FunctionGenerationContext(
      compiling: ir, within: region, into: result, in: ctx)
    let e = nested.demandBasicBlock(sourceEntry)
    nested.insertionPoint = nested.module.llvm.endOf(e)

    // Configure the code generation context.
    if let p = result.prototype.mapping.output {
      setupParameterOrReturnValue(p, at: result.prototype.mapping.inputs.count, in: &nested)
    }
    for (i, p) in result.prototype.mapping.inputs.enumerated() {
      setupParameterOrReturnValue(p, at: i, in: &nested)
    }

    // Translate the instructions of the Hylo function to LLVM.
    let included = blocksToIncorporate(ir)
    for b in nested.dominance where included.contains(b) && !nested.factoredOut.contains(b) {
      guard let i = nested.ir.blocks[b].first else { continue }
      incorporate(from: i, in: &nested)
    }

    ctx = nested.release()
  }

  /// Compiles `start` and the following instructions.
  ///
  /// The LLVM basic block corresponding to the Hylo basic block containing `start` is created if
  /// necessary. The insertion point of `ctx` is moved at the end of that basic block and is not
  /// moved back to its original position.
  ///
  /// - Requires: All instructions dominating `start` have been incorporated.
  private mutating func incorporate(
    from start: AnyInstructionIdentity, in ctx: inout FunctionGenerationContext
  ) {
    let v = ctx.demandBasicBlock(ctx.ir.block(defining: start))
    ctx.insertionPoint = ctx.module.llvm.endOf(v)

    var next: AnyInstructionIdentity? = start
    while let i = next {
      next = incorporate(i, in: &ctx)
    }
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: AnyInstructionIdentity, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    switch ctx.ir.tag(of: i) {
    case IRAccess.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRAccess.self), in: &ctx)
    case IRAccess.End.self:
      return ctx.ir.instruction(after: i)
    case IRAlloca.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRAlloca.self), in: &ctx)
    case IRApply.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRApply.self), in: &ctx)
    case IRApplyBuiltin.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRApplyBuiltin.self), in: &ctx)
    case IRAssumeState.self:
      return ctx.ir.instruction(after: i)
    case IRBranch.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRBranch.self), in: &ctx)
    case IRCase.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRCase.self), in: &ctx)
    case IRCase.End.self:
      return ctx.ir.instruction(after: i)
    case IREnumTag.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IREnumTag.self), in: &ctx)
    case IRConditionalBranch.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRConditionalBranch.self), in: &ctx)
    case IRConstantString.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRConstantString.self), in: &ctx)
    case IRGlobalAccess.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRGlobalAccess.self), in: &ctx)
    case IRImplementation.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRImplementation.self), in: &ctx)
    case IRLoad.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRLoad.self), in: &ctx)
    case IRMemoryCopy.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRMemoryCopy.self), in: &ctx)
    case IRPlaceCast.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRPlaceCast.self), in: &ctx)
    case IRPlaceCast.End.self:
      return ctx.ir.instruction(after: i)
    case IRPointerToPlace.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRPointerToPlace.self), in: &ctx)
    case IRProject.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRProject.self), in: &ctx)
    case IRProperty.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRProperty.self), in: &ctx)
    case IRReturn.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRReturn.self), in: &ctx)
    case IRStore.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRStore.self), in: &ctx)
    case IRSubfield.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRSubfield.self), in: &ctx)
    case IRSwitch.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRSwitch.self), in: &ctx)
    case IRTypeWitness.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRTypeWitness.self), in: &ctx)
    case IRUnreachable.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRUnreachable.self), in: &ctx)
    case IRWitnessTable.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRWitnessTable.self), in: &ctx)
    case IRWitnessTableCapture.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRWitnessTableCapture.self), in: &ctx)
    case IRYield.self:
      return incorporate(ctx.ir.castUnchecked(i, to: IRYield.self), in: &ctx)
    case let s:
      fatalError("unexpected instruction \(s)")
    }
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRAccess.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let v = FrontEnd.IRValue.register(i.erased)
    ctx.value[v] = .some(ctx.value[s.source]!)
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRAlloca.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let v = IRValue.register(i.erased)

    // Is the alloca dynamically sized?
    if let t = s.witness {
      // Read the size of the allocation from the type witness.
      let n = insertLoadTypeSize(from: ctx.value[t]!, in: &ctx)
      let x = ctx.module.llvm.insertAlloca(
        arrayOf: n, ctx.module.llvm.i8, at: ctx.insertionPoint!)
      ctx.module.llvm.setAlignment(ctx.module.dynamicAllocationAlignment().bytes, for: x)
      ctx.value[v] = x.v
    }

    // Size and alignment are determined at compile-time.
    else {
      let t = metadata(s.storage, in: &ctx.module)
      let x = ctx.module.llvm.insertAlloca(t.llvm, atEntryOf: ctx.llvm)
      ctx.module.llvm.setAlignment(t.layout.alignment.bytes, for: x)
      ctx.value[v] = x.v
    }

    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRApply.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)

    // Is the call direct?
    if case .function(let n, _) = s.callee {
      let f = demandFunction(named: n, in: &ctx.module)
      let x = insertArguments(s.arguments, mappedWith: f.prototype.mapping, in: &ctx)
      insertCall(f, with: x, writingResultTo: s.result, in: &ctx)
    }

    // Is the call indirect?
    else {
      let f = codegen(s.callee, in: &ctx)
      let a = types.seenAsTermAbstraction(ctx.ir.type(of: s.callee))!
      let p = prototype(types[a], in: &ctx.module)
      let x = insertArguments(s.arguments, mappedWith: p.mapping, in: &ctx)
      insertCall(f, describedBy: p, with: x, writingResultTo: s.result, in: &ctx)
    }

    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRApplyBuiltin.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let v = FrontEnd.IRValue.register(i.erased)

    switch s.callee {
    case .trap:
      insertTrap(in: &ctx)

    case .addressOf:
      ctx.value[v] = ctx.value[s.arguments[0]]!

    case .zeroinitializer(let t):
      ctx.value[v] = metadata(t, in: &ctx.module).llvm.unsafe[].null

    case .advancedByBytes(let t, let inBounds):
      let p = metadata(types.demand(MachineType.ptr), in: &ctx.module)
      let b = insertLoad(ctx.value[s.arguments[0]]!, instanceOf: p.llvm, in: &ctx)
      let offsets = insertLoad([s.arguments[1]], instancesOf: t, in: &ctx)
      if inBounds {
        ctx.value[v] = ctx.module.llvm.insertGetElementPointerInBounds(
          of: b, typed: ctx.module.llvm.i8, indices: offsets, at: ctx.insertionPoint!).v
      } else {
        ctx.value[v] = ctx.module.llvm.insertGetElementPointer(
          of: b, typed: ctx.module.llvm.i8, indices: offsets, at: ctx.insertionPoint!).v
      }

    case .alloca(let t):
      let n = insertLoad(ctx.value[s.arguments[0]]!, instanceOf: ctx.module.llvm.iptr.t, in: &ctx)
      let b = metadata(t, in: &ctx.module)
      let a = ctx.module.llvm.insertAlloca(arrayOf: n, b.llvm, at: ctx.insertionPoint!)
      ctx.module.llvm.setAlignment(b.layout.alignment.bytes, for: a)
      ctx.value[v] = a.v

    case .add(let o, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertAdd(
        overflow: o.llvm, xs[0].v, xs[1].v, at: ctx.insertionPoint!).v

    case .signedAdditionWithOverflow(let t):
      ctx.value[v] = insertCallBuiltinBinaryWithOverflow(
        IntrinsicFunction.llvm.sadd.with.overflow, for: t, with: s.arguments, in: &ctx)

    case .unsignedAdditionWithOverflow(let t):
      ctx.value[v] = insertCallBuiltinBinaryWithOverflow(
        IntrinsicFunction.llvm.uadd.with.overflow, for: t, with: s.arguments, in: &ctx)

    case .fadd(let f, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      let i = ctx.module.llvm.insertFAdd(xs[0], xs[1], at: ctx.insertionPoint!)
      ctx.module.llvm.setFastMathFlags(f.llvm, for: i)
      ctx.value[v] = i.v

    case .sub(let o, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertSub(
        overflow: o.llvm, xs[0].v, xs[1].v, at: ctx.insertionPoint!).v

    case .signedSubtractionWithOverflow(let t):
      ctx.value[v] = insertCallBuiltinBinaryWithOverflow(
        IntrinsicFunction.llvm.ssub.with.overflow, for: t, with: s.arguments, in: &ctx)

    case .unsignedSubtractionWithOverflow(let t):
      ctx.value[v] = insertCallBuiltinBinaryWithOverflow(
        IntrinsicFunction.llvm.usub.with.overflow, for: t, with: s.arguments, in: &ctx)

    case .fsub(let f, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      let i = ctx.module.llvm.insertFSub(xs[0], xs[1], at: ctx.insertionPoint!)
      ctx.module.llvm.setFastMathFlags(f.llvm, for: i)
      ctx.value[v] = i.v

    case .mul(let o, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertMul(
        overflow: o.llvm, xs[0].v, xs[1].v, at: ctx.insertionPoint!).v

    case .signedMultiplicationWithOverflow(let t):
      ctx.value[v] = insertCallBuiltinBinaryWithOverflow(
        IntrinsicFunction.llvm.smul.with.overflow, for: t, with: s.arguments, in: &ctx)

    case .unsignedMultiplicationWithOverflow(let t):
      ctx.value[v] = insertCallBuiltinBinaryWithOverflow(
        IntrinsicFunction.llvm.umul.with.overflow, for: t, with: s.arguments, in: &ctx)

    case .fmul(let f, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      let i = ctx.module.llvm.insertFMul(xs[0], xs[1], at: ctx.insertionPoint!)
      ctx.module.llvm.setFastMathFlags(f.llvm, for: i)
      ctx.value[v] = i.v

    case .udiv(let e, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertUnsignedDiv(
        exact: e, xs[0], xs[1], at: ctx.insertionPoint!).v

    case .sdiv(let e, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertSignedDiv(
        exact: e, xs[0], xs[1], at: ctx.insertionPoint!).v

    case .fdiv(let f, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      let i = ctx.module.llvm.insertFDiv(xs[0], xs[1], at: ctx.insertionPoint!)
      ctx.module.llvm.setFastMathFlags(f.llvm, for: i)
      ctx.value[v] = i.v

    case .urem(let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertUnsignedRem(xs[0], xs[1], at: ctx.insertionPoint!).v

    case .srem(let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertSignedRem(xs[0], xs[1], at: ctx.insertionPoint!).v

    case .frem(let f, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      let i = ctx.module.llvm.insertFRem(xs[0], xs[1], at: ctx.insertionPoint!)
      ctx.module.llvm.setFastMathFlags(f.llvm, for: i)
      ctx.value[v] = i.v

    case .icmp(let p, let t):
      ctx.value[v] = insertCallBuiltinPredicate(p, for: t, with: s.arguments, in: &ctx)

    case .assumeInitialized(_):
      unreachable("calls to 'assume_initialized' are lowered to 'IRAssumeState' instructions")

    case .shl(let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertShl(xs[0], xs[1], at: ctx.insertionPoint!).v

    case .ashr(let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertAShr(xs[0], xs[1], at: ctx.insertionPoint!).v

    case .lshr(let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertLShr(xs[0], xs[1], at: ctx.insertionPoint!).v

    case .and(let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertBitwiseAnd(xs[0].v, xs[1].v, at: ctx.insertionPoint!).v

    case .or(let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertBitwiseOr(xs[0].v, xs[1].v, at: ctx.insertionPoint!).v

    case .xor(let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertBitwiseXor(xs[0].v, xs[1].v, at: ctx.insertionPoint!).v

    case .fcmp(let f, let p, let t):
      let xs = insertLoad(s.arguments, instancesOf: t, in: &ctx)
      let i = ctx.module.llvm.insertFloatingPointComparison(
        p.llvm, xs[0], xs[1], at: ctx.insertionPoint!)
      ctx.module.llvm.setFastMathFlags(f.llvm, for: i)
      ctx.value[v] = i.v

    case .fptrunc(let from, let to):
      let xs = insertLoad(s.arguments, instancesOf: from, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertFPTrunc(
        xs[0], to: metadata(to, in: &ctx.module).llvm, at: ctx.insertionPoint!).v

    case .fpext(let from, let to):
      let xs = insertLoad(s.arguments, instancesOf: from, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertFPExtend(
        xs[0], to: metadata(to, in: &ctx.module).llvm, at: ctx.insertionPoint!).v

    case .fptoui(let from, let to):
      let xs = insertLoad(s.arguments, instancesOf: from, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertFPToUI(
        xs[0], to: metadata(to, in: &ctx.module).llvm, at: ctx.insertionPoint!).v

    case .fptosi(let from, let to):
      let xs = insertLoad(s.arguments, instancesOf: from, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertFPToSI(
        xs[0], to: metadata(to, in: &ctx.module).llvm, at: ctx.insertionPoint!).v

    case .ctpop(let t):
      let integer = metadata(t, in: &ctx.module)
      let a = insertLoad(ctx.value[s.arguments[0]]!, instanceOf: integer.llvm, in: &ctx)
      let f = ctx.module.llvm.intrinsic(named: IntrinsicFunction.llvm.ctpop, for: [integer.llvm])!
      ctx.value[v] = ctx.module.llvm.insertCall(f, on: [a], at: ctx.insertionPoint!).v

    case .ctlz(let t):
      let integer = metadata(t, in: &ctx.module)
      let xs = [
        insertLoad(ctx.value[s.arguments[0]]!, instanceOf: integer.llvm, in: &ctx),
        ctx.module.llvm.i1.unsafe[].null,
      ]
      let f = ctx.module.llvm.intrinsic(named: IntrinsicFunction.llvm.ctlz, for: [integer.llvm])!
      ctx.value[v] = ctx.module.llvm.insertCall(f, on: xs, at: ctx.insertionPoint!).v

    case .cttz(let t):
      let integer = metadata(t, in: &ctx.module)
      let xs = [
        insertLoad(ctx.value[s.arguments[0]]!, instanceOf: integer.llvm, in: &ctx),
        ctx.module.llvm.i1.unsafe[].null,
      ]
      let f = ctx.module.llvm.intrinsic(named: IntrinsicFunction.llvm.cttz, for: [integer.llvm])!
      ctx.value[v] = ctx.module.llvm.insertCall(f, on: xs, at: ctx.insertionPoint!).v

    case .trunc(let from, let to):
      let xs = insertLoad(s.arguments, instancesOf: from, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertTrunc(
        xs[0], to: metadata(to, in: &ctx.module).llvm, at: ctx.insertionPoint!).v

    case .truncateOrZeroExtend(let from, let to):
      let t = metadata(from, in: &ctx.module)
      let u = metadata(to, in: &ctx.module)
      let a = insertLoad(ctx.value[s.arguments[0]]!, instanceOf: t.llvm, in: &ctx)
      if (t.llvm == u.llvm) {
        ctx.value[v] = a
      } else if t.layout.size.fixed! < u.layout.size.fixed! {
        ctx.value[v] = ctx.module.llvm.insertZeroExtend(a, to: u.llvm, at: ctx.insertionPoint!).v
      } else {
        ctx.value[v] = ctx.module.llvm.insertTrunc(a, to: u.llvm, at: ctx.insertionPoint!).v
      }

    case .truncateOrSignExtend(let from, let to):
      let t = metadata(from, in: &ctx.module)
      let u = metadata(to, in: &ctx.module)
      let a = insertLoad(ctx.value[s.arguments[0]]!, instanceOf: t.llvm, in: &ctx)
      if (t.llvm == u.llvm) {
        ctx.value[v] = a
      } else if t.layout.size.fixed! < u.layout.size.fixed! {
        ctx.value[v] = ctx.module.llvm.insertSignExtend(a, to: u.llvm, at: ctx.insertionPoint!).v
      } else {
        ctx.value[v] = ctx.module.llvm.insertTrunc(a, to: u.llvm, at: ctx.insertionPoint!).v
      }

    case .zext(let from, let to):
      let xs = insertLoad(s.arguments, instancesOf: from, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertZeroExtend(
        xs[0], to: metadata(to, in: &ctx.module).llvm, at: ctx.insertionPoint!).v

    case .sext(let from, let to):
      let xs = insertLoad(s.arguments, instancesOf: from, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertSignExtend(
        xs[0], to: metadata(to, in: &ctx.module).llvm, at: ctx.insertionPoint!).v

    case .uitofp(let from, let to):
      let xs = insertLoad(s.arguments, instancesOf: from, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertUIToFP(
        xs[0], to: metadata(to, in: &ctx.module).llvm, at: ctx.insertionPoint!).v

    case .sitofp(let from, let to):
      let xs = insertLoad(s.arguments, instancesOf: from, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertSIToFP(
        xs[0], to: metadata(to, in: &ctx.module).llvm, at: ctx.insertionPoint!).v

    case .inttoptr:
      let x = insertLoad(ctx.value[s.arguments[0]]!, instanceOf: ctx.module.llvm.iptr.t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertIntToPtr(
        x, to: ctx.module.llvm.ptr, at: ctx.insertionPoint!).v

    case .ptrtoint:
      let x = insertLoad(ctx.value[s.arguments[0]]!, instanceOf: ctx.module.llvm.ptr.t, in: &ctx)
      ctx.value[v] = ctx.module.llvm.insertPtrToInt(
        x, to: ctx.module.llvm.iptr, at: ctx.insertionPoint!).v

    case .atomicReadModifyWrite(let f, let o, let t):
      let u = metadata(t, in: &ctx.module)
      let x = insertLoad(ctx.value[s.arguments[0]]!, instanceOf: ctx.module.llvm.ptr.t, in: &ctx)
      let y = insertLoad(ctx.value[s.arguments[1]]!, instanceOf: u.llvm, in: &ctx)
      let r = ctx.module.llvm.insertAtomicRMW(
        x, operation: f.llvm, value: y, ordering: o.llvm, singleThread: false,
        at: ctx.insertionPoint!)
      ctx.value[v] = r.v

    case .compareExchange(let weak, let success, let failure, let t):
      ctx.value[v] = insertCompareExchange(
        operands: s.operands, type: t, weak: weak,
        successOrdering: success.llvm,
        failureOrdering: failure.llvm,
        in: &ctx)

    case .store(let o, let t):
      let u = metadata(t, in: &ctx.module)
      let x = insertLoad(ctx.value[s.arguments[0]]!, instanceOf: ctx.module.llvm.ptr.t, in: &ctx)
      let y = insertLoad(ctx.value[s.arguments[1]]!, instanceOf: u.llvm, in: &ctx)
      let r = ctx.module.llvm.insertStore(y, to: x, at: ctx.insertionPoint!)
      o.map({ ctx.module.llvm.setOrdering($0.llvm, for: r) })

    case .load(let o, let t):
      let u = metadata(t, in: &ctx.module)
      let x = insertLoad(ctx.value[s.arguments[0]]!, instanceOf: ctx.module.llvm.ptr.t, in: &ctx)
      let r = ctx.module.llvm.insertLoad(u.llvm, from: x, at: ctx.insertionPoint!)
      o.map({ ctx.module.llvm.setOrdering($0.llvm, for: r) })
      ctx.value[v] = r.v

    case .fence(let t, let o):
      ctx.module.llvm.insertFence(o.llvm, singleThread: t, at: ctx.insertionPoint!)
    }

    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRBranch.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let a = ctx.demandBasicBlock(s.target)
    ctx.module.llvm.insertBr(to: a, at: ctx.insertionPoint!)
    return nil
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRCase.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let m = metadata(ctx.ir.type(of: s.source), in: &ctx.module)
    let t = StructType.UnsafeReference(m.llvm)!

    let x = ctx.module.llvm.insertGetStructElementPointer(
      of: ctx.value[s.source]!, typed: t, index: m.layout.propertyToField[1],
      at: ctx.insertionPoint!)
    let v = IRValue.register(i.erased)
    ctx.value[v] = x.v
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IREnumTag.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let m = metadata(ctx.ir.type(of: s.source), in: &ctx.module)

    let tag = m.layout.fields[0]

    // Read the value of the tag, which is always at index 0 but whose size depends on the enum.
    let x0 = ctx.module.llvm.insertGetElementPointerInBounds(
      of: ctx.value[s.source]!, typed: m.llvm, indices: [0], indexType: ctx.module.llvm.i32,
      at: ctx.insertionPoint!)
    let x1 = ctx.module.llvm.insertLoad(tag, from: x0, at: ctx.insertionPoint!)

    // The value of the discriminator may need to be zero-extended, since `enum_tag` is expected
    // to load a `Builtin.word` into register.
    let iptr = ctx.module.llvm.iptr.t
    if tag != iptr.t {
      let x2 = ctx.module.llvm.insertZeroExtend(x1, to: iptr, at: ctx.insertionPoint!)
      ctx.value[.register(i.erased)] = x2.v
    } else {
      ctx.value[.register(i.erased)] = x1.v
    }

    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRConditionalBranch.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let a = ctx.demandBasicBlock(s.onSuccess)
    let b = ctx.demandBasicBlock(s.onFailure)
    ctx.module.llvm.insertCondBr(
      if: ctx.value[s.condition]!, then: a, else: b, at: ctx.insertionPoint!)
    return nil
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRConstantString.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    ctx.value[.register(i.erased)] = demandGlobalString(s.contents, in: &ctx.module)
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR code corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRGlobalAccess.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let x = demandGlobal(s.source, in: &ctx)
    ctx.value[.register(i.erased)] = x.v
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRImplementation.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)

    // Compute the LLVM representation of the table.
    let tableTypeInHylo = ctx.ir.type(of: s.table)
    let (concept, _) = types.seenAsTraitApplication(tableTypeInHylo)!
    let tableType = metadata(conformanceTo: concept, in: &ctx.module)
    let table = codegen(s.table, in: &ctx)

    // The contents of a witness table follow the ordering of its requirements.
    let index = requirements(of: concept).index(of: s.requirement)!
    let part = ctx.module.llvm.insertGetElementPointerInBounds(
      of: table, typed: tableType.llvm,
      indices: [0, index], indexType: ctx.module.llvm.i32,
      at: ctx.insertionPoint!)

    let p = typeOfProperty(s.requirement, usedAsInstanceOf: s.interface, in: &ctx.module)
    let a = ctx.module.llvm.insertLoad(p, from: part, at: ctx.insertionPoint!).v
    ctx.value[.register(i.erased)] = a

    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRLoad.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let t = metadata(ctx.ir.resolved(s.type)!.type, in: &ctx.module)
    let x = ctx.module.llvm.insertLoad(t.llvm, from: ctx.value[s.source]!, at: ctx.insertionPoint!)
    let v = IRValue.register(i.erased)
    ctx.value[v] = x.v
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRMemoryCopy.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let t = metadata(ctx.ir.type(of: s.source), in: &ctx.module)
    let n = t.layout.size.fixed ?? fatalError("unexpected dynamic size")

    let x0 = codegen(s.target, in: &ctx).v
    let x1 = codegen(s.source, in: &ctx).v
    let x2 = ctx.module.llvm.i32.unsafe[].constant(n).v
    _ = ctx.module.llvm.insertMemcpy(
      to: x0, from: x1, count: x2, alignedAt: t.layout.alignment.bytes, at: ctx.insertionPoint!)

    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRPlaceCast.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let v = FrontEnd.IRValue.register(i.erased)
    ctx.value[v] = .some(ctx.value[s.source]!)
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRPointerToPlace.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let v = FrontEnd.IRValue.register(i.erased)
    ctx.value[v] = .some(ctx.value[s.source]!)
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  ///
  /// Code dominated by `i` is compiled into a different function that is passed as a callback to
  /// the subscript. The latter returns the identifier of the basic block to which control flow
  /// should be transferred, if any.
  ///
  /// If `i` is part of a plateau or slide, then `regionBoundary` is the instruction at the start
  /// of the corresponding region. In that case, it serves to identify the basic blocks that have
  /// been incorporated in the function passing the region as a callback.
  ///
  /// The method extends `ctx.factoredOut` with the basic blocks that have been compiled into the
  /// callback. These basic blocks cannot have been visited yet, since they are dominated by `i`.
  /// They shall not be incorporated into the function being compiled.
  internal mutating func incorporate(
    _ i: IRProject.ID, dominatedBy regionBoundary: AnyInstructionIdentity? = nil,
    in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)

    // Otherwise, compile the plateau following the project instruction.
    let (plateau, captures, covered) = definePlateau(dominatedBy: i, in: &ctx)
    ctx.factoredOut.formUnion(covered)

    // The call to the subscript's ramp returns with the identifier of the basic block to which
    // control flow should be transferred. This basic block must be a successor of one of the
    // blocks having been incorporated that is not dominated by `i`.
    let entry = ctx.ir.block(defining: i)
    let successors = covered.elements.reduce(into: IRBlockSet()) { (s, a) in
      for b in ctx.ir.successors(of: a) where (b == entry) || !covered.contains(b) {
        s.insert(b)
      }
    }

    // Determine the basic block at the root of the region in which `i` is being incorporated.
    let regionEntry = regionBoundary.map(ctx.ir.block(defining:)) ?? ctx.ir.entry!

    // Compute the ramp being called and the way in which its arguments are passed.
    let ramp: LLVMValue
    let shape: Prototype
    if case .function(let n, _) = s.callee {
      let f = demandFunction(named: n, in: &ctx.module)
      (ramp, shape) = (f.value.v, f.prototype)
    } else {
      // The call is indirect (e.g., the callee is read from a witness table).
      let a = types.seenAsTermAbstraction(ctx.ir.type(of: s.callee))!
      ramp = codegen(s.callee, in: &ctx)
      shape = prototype(types[a], in: &ctx.module)
    }

    var x = insertArguments(s.arguments, mappedWith: shape.mapping, in: &ctx)
    x.append(plateau.value.v)
    x.append(captures.v)

    // Compute the branches of a switch terminator redirecting control-flow.
    let after = ctx.module.llvm.insertCall(
      ramp, typed: shape.signature.t, on: x, at: ctx.insertionPoint!)
    let i32 = ctx.module.llvm.i32

    let done = ctx.module.llvm.appendBlock(to: ctx.llvm)
    let cases = successors.elements.map { (b: IRBlock.ID) -> SwiftyLLVM.Module.SwitchCase in
      let label = i32.unsafe[].constant(b.rawValue).v
      if ctx.dominance.dominates(regionEntry, b) {
        return (label, ctx.demandBasicBlock(b))
      } else {
        return (label, done)
      }
    }

    // If none of the blocks covered by the plateau has a successor, we can assume the plateau
    // always returns 0 and there is no need for conditional branching.
    if cases.isEmpty {
      ctx.module.llvm.insertBr(to: done, at: ctx.insertionPoint!)
    } else {
      ctx.module.llvm.insertSwitch(
        on: after, cases: cases, default: done, at: ctx.insertionPoint!)
    }

    // If the plateau returns `0`, then the remainder of the function has been incorporated.
    if ctx.result.isPlateau || ctx.result.isRamp {
      ctx.module.llvm.insertReturn(after, at: ctx.module.llvm.endOf(done))
    } else {
      // If we are the ramp of a subscript we should also return.
      ctx.insertionPoint = ctx.module.llvm.endOf(done)
      insertReturn(in: &ctx)
    }

    return nil
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRProperty.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    incorporate(i, in: &ctx) { (me, s) in
      me.storedPropertyIndex(of: s.part, in: s.anchor.scope) ?? unimplemented()
    }
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  ///
  /// If the return value of the function being built is passed by output parameter, this method
  /// assumes that this value has already been stored in the memory referred to that parameter it
  /// inserts `ret void`. Otherwise, the return value is loaded from its corresponding alloca
  /// before being returned.
  internal mutating func incorporate(
    _ i: IRReturn.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    insertReturn(in: &ctx)
    return nil
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRStore.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)
    let x = codegen(s.value, in: &ctx)
    let y = ctx.value[s.target]!
    // TODO: alignment
    ctx.module.llvm.insertStore(x, to: y, at: ctx.insertionPoint!)
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRSubfield.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    incorporate(i, in: &ctx, computingMemberIndexWith: { (_, s) in s.part })
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRSwitch.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)

    // Create one basic block for each successor. The pattern of each case is the value of its
    // offset. The match is exhaustive.
    let bs: [LLVMModule.SwitchCase] = s.successors.enumerated().map { (j, b) in
      let pattern = ctx.module.llvm.iptr.unsafe[].constant(j)
      return (pattern.v, ctx.demandBasicBlock(b))
    }

    // There must be at least one case that we can pick as the default.
    let last = bs.last!
    ctx.module.llvm.insertSwitch(
      on: ctx.value[s.scrutinee]!,
      cases: bs.dropLast(1), default: last.1, at: ctx.insertionPoint!)
    return nil
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRTypeWitness.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)

    // Trivial if the instruction projects a constant.
    if s.operands.isEmpty {
      let w = demandGlobalTypeWitness(s.constructor, in: &ctx.module).v
      ctx.value[.register(i.erased)] = w.v
      return ctx.ir.instruction(after: i.erased)
    }

    let int = ctx.module.llvm.iptr

    // Otherwise, we have to construct a type witness by calling a constructor.
    let u = types.cast(s.constructor, to: UniversalType.self)!
    let witnessType = rawType(witnessOf: types[u].head, in: &ctx.module)
    let constructor = demandTypeWitnessConstructor(u, in: &ctx.module)
    let arguments = s.operands.map { (x) in
      ctx.module.llvm.insertPtrToInt(ctx.value[x]!, to: int, at: ctx.insertionPoint!).v
    }

    let witness = ctx.module.llvm.insertAlloca(witnessType, atEntryOf: ctx.result.value)
    ctx.module.llvm.setAlignment(ctx.module.typeWitnessAlignment().bytes, for: witness)
    let xs = insertTemporaryArray(of: int, initializedWith: arguments, in: &ctx)
    _ = ctx.module.llvm.insertCall(constructor, on: [witness.v, xs], at: ctx.insertionPoint!)

    ctx.value[.register(i.erased)] = witness.v
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRUnreachable.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    ctx.module.llvm.insertUnreachable(at: ctx.insertionPoint!)
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRWitnessTable.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)

    // A witness table is composed of a field for each requirement of the trait whose conformance
    // is witnessed (i.e., the table's entries), followed by the table's captures.
    let abstractTableType = metadata(s.witnessType, in: &ctx.module)
    let entriesType = StructType.UnsafeReference(abstractTableType.llvm)!
    let entriesSize = ctx.module.llvm.layout.storageSize(of: entriesType)

    // Captures are represented as a sequence of pointers laid out contiguously in the order in
    // which they appear in the instruction.
    let storageSize = entriesSize + (ctx.module.llvm.layout.pointerSize * s.captures.count)

    // Allocate storage for the entire table.
    let tableRawType = ctx.module.llvm.arrayType(storageSize, ctx.module.llvm.i8)
    let storage = ctx.module.llvm.insertAlloca(tableRawType, atEntryOf: ctx.result.value)
    ctx.module.llvm.setAlignment(abstractTableType.layout.alignment.bytes, for: storage)

    // Store the entries.
    for (i, e) in s.entries.enumerated() {
      let v = codegen(e, in: &ctx)
      let p = ctx.module.llvm.insertGetStructElementPointer(
        of: storage, typed: entriesType, index: i, at: ctx.insertionPoint!)
      ctx.module.llvm.insertStore(v, to: p, at: ctx.insertionPoint!)
    }

    let table = ctx.module.llvm.insertGetElementPointerInBounds(
      of: storage, typed: tableRawType,
      indices: [0], indexType: ctx.module.llvm.i32,
      at: ctx.insertionPoint!)

    // Store the captures, if any.
    if !s.captures.isEmpty {
      // The computation of an individual capture's offset is justified by the assertions made
      // during the computation of the storage's size and alignment.
      let stride = ctx.module.llvm.layout.pointerSize
      for (i, c) in s.captures.enumerated() {
        let x0 = codegen(c, in: &ctx)
        let x1 = ctx.module.llvm.insertGetElementPointerInBounds(
          of: table, typed: ctx.module.llvm.i8,
          indices: [entriesSize + (i * stride)], indexType: ctx.module.llvm.i32,
          at: ctx.insertionPoint!)
        ctx.module.llvm.insertStore(x0, to: x1, at: ctx.insertionPoint!)
      }
    }

    ctx.value[.register(i.erased)] = table.v
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRWitnessTableCapture.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    let s = ctx.ir.at(i)

    let abstractTableTypeInHylo = ctx.ir.type(of: s.source)
    let abstractTableType = metadata(abstractTableTypeInHylo, in: &ctx.module)

    // Compute a pointer to the start of the witness table.
    let x0 = codegen(s.source, in: &ctx)

    // Move the pointer to the end of the table's entries.
    let x1 = ctx.module.llvm.insertGetElementPointerInBounds(
      of: x0, typed: abstractTableType.llvm,
      indices: [1], indexType: ctx.module.llvm.i32,
      at: ctx.insertionPoint!)

    // Move the pointer to the selected capture.
    let x2 = ctx.module.llvm.insertGetElementPointerInBounds(
      of: x1, typed: ctx.module.llvm.ptr,
      indices: [s.index], indexType: ctx.module.llvm.i32,
      at: ctx.insertionPoint!)

    let x3 = ctx.module.llvm.insertLoad(ctx.module.llvm.ptr, from: x2, at: ctx.insertionPoint!)
    ctx.value[.register(i.erased)] = x3.v
    return ctx.ir.instruction(after: i.erased)
  }

  /// Generates the LLVM IR corresponding to `i`.
  internal mutating func incorporate(
    _ i: IRYield.ID, in ctx: inout FunctionGenerationContext
  ) -> AnyInstructionIdentity? {
    // Compile the slide following the yield instruction.
    let (slide, captures) = defineSlide(dominatedBy: i, in: &ctx)

    // Call the plateau, which will call the slide.
    let instruction = ctx.ir.at(i)

    let (plateau, environment) = ctx.insertExtractPlateau()
    let control = ctx.module.llvm.insertCall(
      plateau, typed: ctx.module.plateau.t,
      on: [
        // projected value
        ctx.value[instruction.projectee]!,
        // the plateau's environment
        environment,
        // the slide
        slide.value.v,
        // the slide's environment
        captures.v,
      ],
      at: ctx.insertionPoint!)

    // Return from the ramp with the result of the plateau.
    ctx.module.llvm.insertReturn(control, at: ctx.insertionPoint!)
    return nil
  }

  /// Generates the LLVM IR corresponding to `i`, which projects a part of a whole, applying
  /// `memberIndex` to compute the logical index of the part being accessed.
  private mutating func incorporate<T: IRPart>(
    _ i: T.ID, in ctx: inout FunctionGenerationContext,
    computingMemberIndexWith memberIndex: (inout Self, T) -> Int
  ) {
    let s = ctx.ir.at(i)

    // Compute the LLVM representation of the whole.
    let wholeTypeInHylo = ctx.ir.type(of: s.whole)
    let whole = codegen(s.whole, in: &ctx)

    // Lookup the offset of the property.
    let index = memberIndex(&self, s)

    // Do we have to read the offset from a type witness?
    if let witness = s.wholeWitness {
      // Get the base address of the record offsets.
      let recordOffsets = insertGetRecordOffsets(
        ctx.value[witness]!, at: ctx.insertionPoint!, in: &ctx.module)

      // Load the offset of the property.
      let offsetAddress = ctx.module.llvm.insertGetElementPointerInBounds(
        of: recordOffsets, typed: ctx.module.llvm.iptr,
        indices: [index], indexType: ctx.module.llvm.i32, at: ctx.insertionPoint!)
      let offset = ctx.module.llvm.insertLoad(
        ctx.module.llvm.iptr, from: offsetAddress, at: ctx.insertionPoint!)

      // Advance the base address of the whole by the offset of the part.
      let a = ctx.module.llvm.insertGetElementPointerInBounds(
        of: whole, typed: ctx.module.llvm.i8, indices: [offset.v], at: ctx.insertionPoint!)
      ctx.value[.register(i.erased)] = a.v
    }

    // Otherwise we can compute the offset at compile-time.
    else {
      let a = insertGetFieldAddress(at: index, in: whole, instanceOf: wholeTypeInHylo, in: &ctx)
      ctx.value[.register(i.erased)] = a
    }
  }

  /// Returns the result of `demandFunction(_:in:)` with the identity of `f`, which is declared in
  /// the module being compiled.
  private mutating func demandFunction(
    named f: IRFunction.Name, in ctx: inout ModuleGenerationContext
  ) -> FunctionMetadata {
    let g = self[ctx.hylo].ir.identity(function: f)!
    return demandFunction(g, in: &ctx)
  }

  /// Returns the result of `demandFunction(_:in:)` with the identity of `f`, which is declared in
  /// the module being compiled.
  private mutating func demandFunction(
    _ f: IRFunction.ID, in ctx: inout ModuleGenerationContext
  ) -> FunctionMetadata {
    let g = self[ctx.hylo].ir[f]
    return demandFunction(g, in: &ctx)
  }

  /// Returns the LLVM function corresponding to `ir`, declaring it if necessary.
  ///
  /// If `ir` is a subscript, the result is the function that represents its ramp, which accepts a
  /// caller plateau and its environment as extra parameters. Slides are declared during the code
  /// generation of a subscript and are typically never called directly from another context.
  private mutating func demandFunction(
    _ ir: IRFunction, in ctx: inout ModuleGenerationContext
  ) -> FunctionMetadata {
    if let existing = ctx.functionMetadata[ir.name] {
      return existing
    }

    let name = llvmName(function: ir.name)
    let p = prototype(ir.signature.head(), in: &ctx)
    let v = ctx.llvm.declareFunction(name, p.signature)
    setupAttributes(of: v, compiledFrom: ir, in: &ctx)

    let m = FunctionMetadata(prototype: p, value: v, isRamp: ir.isSubscript)
    ctx.functionMetadata[ir.name] = m
    return m
  }

  /// Returns the LLVM function corresponding to `ir`, which is a function defined in the standard
  /// library, declaring it if necessary.
  private mutating func demandStandardLibraryFunction(
    _ ir: StandardLibraryEntity, in ctx: inout ModuleGenerationContext
  ) -> FunctionMetadata {
    let demanded = IRFunction.Name.lowered(standardLibraryDeclaration(ir))
    if let existing = ctx.functionMetadata[demanded] {
      return existing
    }

    let standardLibrary = self.identity(module: Module.standardLibraryName)!
    let g = self[standardLibrary].ir.identity(function: demanded)!
    return demandFunction(self[standardLibrary].ir[g], in: &ctx)
  }

  /// Returns the prototype of a LLVM IR function corresponding to a Hylo IR function whose
  /// signature is `a`.
  ///
  /// The result is computed by determining how the parameters of the Hylo IR function should be
  /// represented in the corresponding LLVM IR function. Some parameters may be erased and, in the
  /// case of subscripts, some additional parameters may be inserted.
  ///
  /// - Requires: `a` has an empty environment.
  private mutating func prototype(
    _ a: Arrow, in ctx: inout ModuleGenerationContext
  ) -> Prototype {
    assert(a.environment == .void)

    let maxFootprint = ctx.llvm.layout.pointerSize
    var inputMap: [Prototype.Parameter] = .init(minimumCapacity: a.inputs.count + 1)
    var inputs: [LLVMType] = []

    // The input parameters of the IR function come first.
    for p in a.inputs {
      let t = metadata(p.type, in: &ctx)

      // Parameters of size 0 are simply ignored.
      if t.layout.size == 0 {
        inputMap.append(.init(type: t, convention: .erased))
      }

      // `let` and `sink` with a small footprint are passed into registers. Other parameters are
      // passed by reference.
      else if (t.layout.size <= maxFootprint) && AccessEffectSet.functional.contains(p.access) {
        inputMap.append(.init(type: t, convention: .byValue(inputs.count)))
        inputs.append(t.llvm)
      } else {
        inputMap.append(.init(type: t, convention: .byReference(inputs.count)))
        inputs.append(ctx.llvm.ptr.t)
      }
    }

    // Is `f` a subscript?
    if a.style == .bracketed {
      // Otherwise, `f` is compiled as a ramp, which accepts two extra parameters for the caller's
      // plateau and its environment.
      inputs.append(ctx.llvm.functionPointer.t)
      inputs.append(ctx.llvm.ptr.t)

      let u = metadata(.void, in: &ctx)
      let t = ctx.llvm.functionType(from: inputs, to: ctx.llvm.i32.t)
      return .init(
        signature: t,
        mapping: .init(inputs: inputMap, output: .init(type: u, convention: .erased)))
    }

    // Otherwise, the return value depends on the size of its type.
    else {
      let o = metadata(a.output, in: &ctx)

      // Can the result be erased?
      if o.layout.size == 0 {
        let t = ctx.llvm.functionType(from: inputs)
        return .init(
          signature: t,
          mapping: .init(inputs: inputMap, output: .init(type: o, convention: .erased)))
      }

      // Can the result be returned by value?
      else if let n = o.layout.size.fixed, n <= maxFootprint {
        let t = ctx.llvm.functionType(from: inputs, to: o.llvm)
        return .init(
          signature: t,
          mapping: .init(inputs: inputMap, output: .init(type: o, convention: .byValue(-1))))
      }

      // The result is returned by output parameter.
      else {
        let n = inputs.count
        let t = ctx.llvm.functionType(from: Array(inputs, terminatedBy: ctx.llvm.ptr.t))
        return .init(
          signature: t,
          mapping: .init(inputs: inputMap, output: .init(type: o, convention: .byReference(n))))
      }
    }
  }

  /// Configures the attributes of `g`, which is the LLVM function to which `ir` compiles.
  private mutating func setupAttributes(
    of g: Function.UnsafeReference, compiledFrom ir: IRFunction,
    in ctx: inout ModuleGenerationContext
  ) {
    if isPrivate(ir.name) {
      assert(ir.isDefined || externCName(of: ir.name) != nil)
      ctx.llvm.setLinkage(.private, for: g)
    }
  }

  /// Configures `ctx` with so that code generation can handle uses of `p`, which is the `i`-th
  /// parameter of the function being compiled to LLVM.
  ///
  /// This method extends `ctx.value` so that it maps the representation of `p` in Hylo IR to its
  /// corresponding representation in LLVM IR. There are three cases to handle:
  ///
  /// * `p` has been erased, in which case it should map to a 0-byte alloca.
  /// * `p` is passed by value, in which case it should map to an alloca containing that value.
  /// * `p` is passed by reference, in which case it can be mapped directly.
  ///
  /// Instructions necessary to setup the mapping are inserted at the current entry point, which
  /// is assumed to be in the entry of the function being built.
  private func setupParameterOrReturnValue(
    _ p: Prototype.Parameter, at i: Int, in ctx: inout FunctionGenerationContext
  ) {
    let v = FrontEnd.IRValue.parameter(i)

    switch p.convention {
    case .erased:
      // `p` has been erased and can thus be represented by a 0-byte alloca.
      let x = ctx.module.llvm.insertAlloca(ctx.module.empty, at: ctx.insertionPoint!)
      ctx.value[v] = x.v

    case .byValue(let j):
      // The argument to `p` is passed by value. Store it into an alloca so that it can be read
      // from memory in subsequent operations. Memory to register promotion (mem2reg) will get rid
      // of needless load/stores later.
      let m = ctx.result.prototype.mapping
      let t = (j >= 0) ? m.inputs[j].type : m.output!.type
      let x = ctx.module.llvm.insertAlloca(t.llvm, at: ctx.insertionPoint!)
      ctx.module.llvm.setAlignment(t.layout.alignment.bytes, for: x)
      if j >= 0 {
        ctx.module.llvm.insertStore(
          ctx.llvm.unsafe[].parameters[j], to: x, at: ctx.insertionPoint!)
        // TODO: Alignment
      }
      ctx.value[v] = x.v

    case .byReference(let j):
      // The argument to `p` is passed by reference. It is already in memory.
      ctx.value[v] = ctx.llvm.unsafe[].parameters[j].v
    }
  }

  /// Returns the set of blocks whose instructions have to be incorporated in the LLVM function
  /// representing the entry of `ir`.
  ///
  /// If `ir` is a subscript, then the result contains all the basic blocks that are part of its
  /// ramp. Otherwise, the result is the set of basic blocks in `ir`.
  private func blocksToIncorporate(_ ir: IRFunction) -> IRBlockSet {
    if ir.isSubscript, let e = ir.entry {
      var result = IRBlockSet()
      var work = [e]
      while let b = work.popLast() {
        result.insert(b)
        if !ir.contains(in: b, IRYield.self) {
          work.append(contentsOf: ir.successors(of: b).filter({ (n) in !result.contains(n) }))
        }
      }
      return result
    } else {
      return .init(ir.blocks.addresses)
    }
  }

  /// Returns the value of `g`, declaring it if necessary.
  private mutating func demandGlobal(
    _ g: IRGlobal, in ctx: inout FunctionGenerationContext
  ) -> LLVMValue {
    switch g.name {
    case .lowered(let d):
      return demandGlobalBinding(g, named: d, in: &ctx)
    case .witness(let t):
      return demandGlobalTypeWitness(t, in: &ctx.module).v
    }
  }

  /// Returns the value of `g`, which is introduced by `d`, declaring it if necessary.
  private mutating func demandGlobalBinding(
    _ g: IRGlobal, named d: BindingDeclaration.ID, in ctx: inout FunctionGenerationContext
  ) -> LLVMValue {
    let getter = demandGlobalBindingGetter(g, named: d, in: &ctx.module)
    return ctx.module.llvm.insertCall(getter, on: [], at: ctx.insertionPoint!).v
  }

  /// Returns the getter of `g`, which is introduced by `d`, declaring it if necessary.
  ///
  /// A global bindings is compiled into three symbols denoting its storage, its initializer, and
  /// its getter. All three symbols are defined in the module in which the global is declared. The
  /// storage and initializer are always private; only the the getter is exported.
  ///
  /// Constants are initialized lazily the first time their getter is applied using the following
  /// thread-safe algorithm:
  ///
  ///     while true {
  ///       let (payload, is_unallocated) = cmpxchg(handle, 0, 1)
  ///       if is_unallocated {
  ///         let p = malloc(global_size())
  ///         global_init(p)
  ///         store_atomic(handle, p)
  ///         return p
  ///       }
  ///
  ///       match payload & 0b11 {
  ///         case 1 { continue }
  ///         case 0 { return payload & ~0b11 }
  ///         case _ {
  ///           let (_, acquired) = cmpxchg(handle, payload, 1)
  ///           if acquired {
  ///             let p = payload & ~0b11
  ///             global_init(p)
  ///             store_atomic(handle, p)
  ///             return p
  ///           }
  ///         }
  ///       }
  ///     }
  ///
  /// `handle` points to a pair made of a pointer-sized integer and a possibly empty buffer called
  /// *header* and *payload*, respectively (see: `allocateGlobalBindingStorage(_:in:)`). The header
  /// encodes a pointer to the global's value and doubles as a lock acquired when `cmpxchg` stores
  /// a bit. `global_size` returns the size of the global's representation in case it is not known
  /// at compile-time and `global_init` is the global's initializer.
  private mutating func demandGlobalBindingGetter(
    _ g: IRGlobal, named d: BindingDeclaration.ID,in ctx: inout ModuleGenerationContext
  ) -> SwiftyLLVM.Function.UnsafeReference {
    let getterName = llvmName(global: g.name)
    if let existing = ctx.llvm.function(named: getterName) {
      return existing
    }

    let getterType = ctx.llvm.functionType(from: [], to: ctx.llvm.ptr.t)
    let getter = ctx.llvm.declareFunction(getterName, getterType)

    // Nothing more to do if the global is declared in a different module.
    if d.module != ctx.hylo { return getter }

    // Otherwise, we must define the getter.
    if isPrivate(d) { ctx.llvm.setLinkage(.private, for: getter) }

    /// The storage of the global, allocated in the module being compiled.
    let (handle, onHeap) = allocateGlobalBindingStorage(g, in: &ctx)
    /// The getter's entry
    let entry = ctx.llvm.appendBlock(to: getter)
    /// The start of the algorithm.
    let start = ctx.llvm.appendBlock(to: getter)
    /// Where control flow jumps if the payload is not allocated.
    let allocate = ctx.llvm.appendBlock(to: getter)
    /// Where control flow jumps to check whether the payload is initialized.
    let checkInitialized = ctx.llvm.appendBlock(to: getter)
    /// Where control flow jumps to acquire the initialization lock.
    let acquireInitialize = ctx.llvm.appendBlock(to: getter)
    /// Where control flow jumps to initialize the payload.
    let initialize = ctx.llvm.appendBlock(to: getter)
    /// Where control when the global is ready to use.
    let done = ctx.llvm.appendBlock(to: getter)

    ctx.llvm.insertBr(to: start, at: ctx.llvm.endOf(entry))

    // (payload, is_unallocated) = cmpxchg(handle, 0, 1)
    let iptr = ctx.llvm.iptr
    var cursor = ctx.llvm.endOf(start)
    let response = ctx.llvm.insertAtomicCmpXchg(
      handle, old: iptr.unsafe[].zero, new: iptr.unsafe[].constant(1),
      successOrdering: .acquire, failureOrdering: .acquire, weak: false, singleThread: false,
      at: cursor)

    // If compare-and-exchange succeeded, then we've acquired the initialization lock and become
    // responsible for allocating and initializing the payload. If it failed, the value read from
    // memory is either a pointer to the payload, tagged with on its second lowest bit with its
    // initialization status, or the information that another thread acquired the lock.
    let x0 = ctx.llvm.insertExtractValue(from: response, at: 1, at: cursor)
    ctx.llvm.insertCondBr(if: x0, then: allocate, else: checkInitialized, at: cursor)

    // First case: we're responsible for allocation and initialization.
    ctx.llvm.insertUnreachable(at: ctx.llvm.endOf(allocate))
    unimplemented(if: onHeap, "dynamically-sized global bindings")

    // Second case: is the payload initialized?
    cursor = ctx.llvm.endOf(checkInitialized)
    let payload = ctx.llvm.insertExtractValue(from: response, at: 0, at: cursor)
    let tag = ctx.llvm.insertBitwiseAnd(payload, iptr.unsafe[].constant(3), at: cursor)
    ctx.llvm.insertSwitch(
      on: tag,
      cases: [
        (iptr.unsafe[].constant(0b00).v, done),   // Payload is initialized
        (iptr.unsafe[].constant(0b01).v, start),  // Someone else acquired the lock
      ],
      default: acquireInitialize, at: cursor)     // Let's apply for the job.

    // (_, acquired) = cmpxchg(handle, payload, 1)
    cursor = ctx.llvm.endOf(acquireInitialize)
    let x1 = ctx.llvm.insertAtomicCmpXchg(
      handle, old: payload, new: iptr.unsafe[].constant(1),
      successOrdering: .acquire, failureOrdering: .acquire, weak: true, singleThread: false,
      at: cursor)
    let lockAcquired = ctx.llvm.insertExtractValue(from: x1, at: 1, at: cursor)
    ctx.llvm.insertCondBr(if: lockAcquired, then: initialize, else: start, at: cursor)

    // Initialization lock's been acquired.
    cursor = ctx.llvm.endOf(initialize)
    let initializer = demandFunction(g.initializer!, in: &ctx)
    let payloadPattern = ctx.llvm.insertBitwiseAnd(
      payload, iptr.unsafe[].constant(-4), at: cursor)
    let payloadSansTag = ctx.llvm.insertIntToPtr(payloadPattern, at: cursor)

    switch initializer.prototype.mapping.output!.convention {
    case .erased:
      _ = ctx.llvm.insertCall(initializer.value, on: [], at: cursor)
    case .byReference:
      _ = ctx.llvm.insertCall(initializer.value, on: [payloadSansTag.v], at: cursor)
    case .byValue:
      let r = ctx.llvm.insertCall(initializer.value, on: [], at: cursor)
      ctx.llvm.insertStore(r, to: payloadSansTag, at: cursor)
    }

    let r0 = ctx.llvm.insertStore(payloadPattern, to: handle, at: cursor)
    ctx.llvm.setOrdering(.release, for: r0)
    ctx.llvm.insertReturn(payloadSansTag, at: cursor)

    // Payload's already initialized.
    cursor = ctx.llvm.endOf(done)
    let r1 = ctx.llvm.insertIntToPtr(payload, at: cursor)
    ctx.llvm.insertReturn(r1, at: cursor)

    return getter
  }

  /// Generates IR allocating the storage of `g` returning the allocation and a flag indicating
  /// whether `g`'s value should be stored on heap.
  ///
  /// This method allocates a global pair `{Int, Int8[p + s]}`, aligned at 4 bytes or more. The
  /// first and second components are referred to as the *header* and *payload* hereafter.
  ///
  /// If the size of the global's value is known at compile-time, then `s` is equal to that size
  /// and the header stores a pointer to payload offset by `p`, which is the padding necessary to
  /// satisfy the alignment requirement of the global's value. In this case, the global's value is
  /// intended to be stored in the payload eventually.
  ///
  /// If the size of the global's value is not known at compile-time, then `p + s = 0` and the
  /// header stores a null pointer. In this case, the global's value is intended to be stored on
  /// the heap eventually.
  ///
  /// In both cases, the second lowest bit of the header is set to specify that the global is not
  /// initialized. This flag will be modified by the global's getter.
  ///
  /// - Requires: `g` is declared in the current module,
  private mutating func allocateGlobalBindingStorage(
    _ g: IRGlobal, in ctx: inout ModuleGenerationContext
  ) -> (SwiftyLLVM.GlobalVariable.UnsafeReference, requiresDynamicAllocation: Bool) {
    let iptr = ctx.llvm.iptr

    // Compute the size and padding of the payload.
    assert(ctx.llvm.layout.preferredAlignment(of: iptr) >= 4)
    let t = metadata(g.storageType, in: &ctx)
    let a = max(ctx.llvm.layout.preferredAlignment(of: iptr), t.layout.alignment.bytes)
    let p = max(ctx.llvm.layout.pointerSize - a, 0)
    let padded = t.layout.size.fixed.map({ (s) in s + p })

    // Allocate the pair.
    let storage = ctx.llvm.structType(
      [iptr.t, ctx.llvm.arrayType(padded ?? 0, ctx.llvm.i8).t])
    let handle = ctx.llvm.addGlobalVariable(nil, storage)
    ctx.llvm.setAlignment(a, for: handle)
    ctx.llvm.setLinkage(.private, for: handle)

    // Initialize the pair.
    if let n = padded {
      let head = ctx.llvm.constantGetElementPointer(
        of: handle, typed: storage, indices: [
          ctx.llvm.i32.unsafe[].constant(1).v,
          ctx.llvm.i32.unsafe[].constant(p).v,
        ])
      let tail = ctx.llvm.arrayConstant(bytes: repeatElement(0, count: n))
      let x0 = ctx.llvm.constantPointerToInteger(bitPattern: head)
      let x1 = ctx.llvm.constantAdd(x0, iptr.unsafe[].constant(2))
      let initializer = ctx.llvm.structConstant(of: storage, aggregating: [x1, tail.v])
      ctx.llvm.setInitializer(initializer, for: handle)
    } else {
      let head = iptr.unsafe[].constant(2)
      let tail = ctx.llvm.arrayConstant(bytes: repeatElement(0, count: 0))
      let initializer = ctx.llvm.structConstant(of: storage, aggregating: [head.v, tail.v])
      ctx.llvm.setInitializer(initializer, for: handle)
    }

    return (handle, padded == nil)
  }

  /// Returns a global LLVM variable representing a witness of `t`, declaring it if necessary.
  ///
  /// This method can only be used to form witnesses of closed types (i.e., types in which no
  /// generic parameter occurs free). Use `insertTypeWitness(_:reusing:at:in:in:)` to construct
  /// witnesses of non-closed types (e.g., `Pointer<T>` where `T` is a parameter).
  ///
  /// - Requires: `t` closed and dealiased.
  private mutating func demandGlobalTypeWitness(
    _ t: AnyTypeIdentity, in ctx: inout ModuleGenerationContext
  ) -> SwiftyLLVM.GlobalVariable.UnsafeReference {
    let name = llvmName(global: .witness(t))
    if let existing = ctx.llvm.global(named: name) {
      return existing
    }

    // Compute the offsets of each member, if known.
    var offsets: [Int] = []
    let m = metadata(t, in: &ctx)
    if !m.layout.size.isDynamic, let s = StructType.UnsafeReference(m.llvm) {
      for i in m.layout.propertyToField {
        offsets.append(i > 0 ? ctx.llvm.layout.offset(of: i, in: s) : 0)
      }
    } else {
      assert(m.layout.propertyToField.isEmpty)
    }

    // TODO: Resilience

    // Declare the symbol.
    let int = ctx.llvm.iptr
    let witnessType = ctx.llvm.structType(
      Array(ctx.typeWitnessHeader.t, prependedTo: repeatElement(int.t, count: offsets.count)))
    let symbol = ctx.llvm.declareGlobalVariable(name, witnessType)

    ctx.llvm.setAlignment(ctx.typeWitnessAlignment().bytes, for: symbol)
    ctx.llvm.setLinkage(.private, for: symbol)

    // Build the value of the witness.
    let sizeAndAlignment = ctx.llvm.i64.unsafe[].constant(
      UInt64((m.layout.size.fixed ?? 0) << 16) | UInt64(m.layout.alignment.bytes))
    let head = ctx.llvm.structConstant(
      of: ctx.typeWitnessHeader, aggregating: [sizeAndAlignment.v])
    let tail = offsets.map({ (o) in int.unsafe[].constant(o).v })

    // Define the symbol.
    let initializer = ctx.llvm.structConstant(
      of: witnessType, aggregating: Array(head.v, prependedTo: tail))
    ctx.llvm.setInitializer(initializer, for: symbol)
    ctx.llvm.setGlobalConstant(true, for: symbol)

    return symbol
  }

  /// Returns a function implementing a type witness constructor for applications of `t`.
  private mutating func demandTypeWitnessConstructor(
    _ t: UniversalType.ID, in ctx: inout ModuleGenerationContext
  ) -> SwiftyLLVM.Function.UnsafeReference {
    let name = mangled(IRFunction.Name.typeWitnessConstructor(t))
    if let existing = ctx.llvm.function(named: name) {
      return existing
    }

    let ptr = ctx.llvm.ptr
    let int = ctx.llvm.iptr
    let i32 = ctx.llvm.i32
    let i64 = ctx.llvm.i64

    // Declare the witness constructor.
    let constructor = ctx.llvm.declareFunction(name, ctx.typeWitnessConstructor)

    // The linkage of the constructor depends on the type being witnessed. If it's struct or enum,
    // then linkage depends on the visibility of its declaration. If it's structural, then we can
    // assume all definitions are identical.
    if let d = declaration(whereStructOrEnum: types[t].head) {
      if isPrivate(d) {
        ctx.llvm.setLinkage(.private, for: constructor)
        assert(d.module == ctx.hylo)
      } else {
        ctx.llvm.setLinkage(.external, for: constructor)
        if d.module != ctx.hylo { return constructor }
      }
    } else {
      // Note: since witness constructors of structural types should all be identical, we may want
      // to have them get eventually merged in final libraries.
      ctx.llvm.setLinkage(.private, for: constructor)
    }

    // We're here because we must define the constructor, either because the type being witnessed
    // is structural or because it is declared in the current module.
    let e = ctx.llvm.appendBlock(to: constructor)
    var p = ctx.llvm.endOf(e)

    // The first parameter denotes the witness being initialized; the second parameter is an array
    // containing the witnesses of the type arguments.
    let receiver = constructor.unsafe[].parameters[0]
    var witnesses: [AnyTypeIdentity: (LLVMValue, knownEvaluated: Bool)] = [:]
    for (i, argument) in types[t].parameters.enumerated() {
      let v = ctx.llvm.insertGetElementPointerInBounds(
        of: constructor.unsafe[].parameters[1], typed: ptr, indices: [i], indexType: i32, at: p)
      witnesses[argument.erased] = (ctx.llvm.insertLoad(int, from: v, at: p).v, false)
    }

    // Are there fields of which we have to compute the offsets?
    if let rs = fields(of: types[t].head, visibleFrom: ctx.hylo) {
      let offsets = insertGetRecordOffsets(receiver.v, at: p, in: &ctx)

      // Can we compute the layout at compile-time?
      if let layout = record(fields: rs, in: &ctx) {
        let sizeAndAlignment = ctx.llvm.i64.unsafe[].constant(
          UInt64((layout.size.fixed ?? 0) << 16) | UInt64(layout.alignment.bytes)).v
        ctx.llvm.insertStore(sizeAndAlignment, to: receiver, at: p)

        let d = ctx.llvm.structType(layout.fields, packed: true)
        for i in layout.propertyToField {
          let n = i > 0 ? ctx.llvm.layout.offset(of: i, in: d) : 0
          let o = ctx.llvm.insertGetElementPointerInBounds(
            of: offsets, typed: int, indices: [i], indexType: ctx.llvm.i32, at: p)
          ctx.llvm.insertStore(int.unsafe[].constant(n), to: o, at: p)
        }
      }

      // Is there just a single member?
      else if let m = rs.uniqueElement {
        let w = insertTypeWitness(m, reusing: &witnesses, at: &p, in: constructor, in: &ctx)
        let sizeAndAlignment = ctx.llvm.insertLoad(i64, from: w, at: p)
        ctx.llvm.insertStore(sizeAndAlignment, to: receiver, at: p)
        ctx.llvm.insertStore(int.unsafe[].constant(0), to: offsets, at: p)
      }

      // Otherwise, compute the layout at run-time.
      else {
        // Create a buffer with the witnesses of all stored members.
        let membersType = ctx.llvm.arrayType(rs.count, ptr)
        let members = ctx.llvm.insertAlloca(membersType, atEntryOf: constructor)
        for (i, m) in rs.enumerated() {
          let argument = insertTypeWitness(
            m, reusing: &witnesses, at: &p, in: constructor, in: &ctx)
          let parameter = ctx.llvm.insertGetElementPointerInBounds(
            of: members, typed: membersType, indices: [0, i], indexType: i32, at: p)
          ctx.llvm.insertStore(argument, to: parameter, at: p)
        }

        let length = int.unsafe[].constant(rs.count)
        let sizeAndAlignment = insertCallStandardLibraryFunction(
          .initializeRecordOffsets, with: [offsets.v, members.v, length.v],
          at: p, in: constructor, in: &ctx)
        ctx.llvm.insertStore(sizeAndAlignment, to: receiver, at: p)
      }
    } else {
      unimplemented("type witness constructor for \(show(t))")
    }

    ctx.llvm.insertReturn(at: p)
    return constructor
  }

  /// Returns the internal representation of a Hylo string (i.e., an instance of `Hylo.String`)
  /// equal to `value` and whose contents are allocated statically.
  private func demandGlobalString(
    _ value: String, in ctx: inout ModuleGenerationContext
  ) -> LLVMValue {
    // Did we compute the representation already?
    if let v = ctx.strings[value] { return v }

    let iptr = ctx.llvm.iptr
    let payloadSize = value.utf8.count
    let pointerSize = ctx.llvm.layout.pointerSize

    // Do the contents fit inline storage?
    if (payloadSize < pointerSize) && (pointerSize <= 8) {
      var units = UInt64(truncatingIfNeeded: payloadSize) << 2
      for (i, u) in value.utf8.enumerated() {
        units |= UInt64(u) << ((i + 1) * 8)
      }
      let v = iptr.unsafe[].constant(units).v
      ctx.strings[value] = v
      return v
    }

    // Contents must be allocated in static memory.
    let name = String(FNV1.hash(value.utf8, into: FNV1.u128()).state, radix: 36)
    let payload = ctx.llvm.arrayConstant(bytes: Array(value.utf8, terminatedBy: 0))
    let storage = ctx.llvm.structType([iptr.t, iptr.t, iptr.t, payload.unsafe[].type])
    let symbol = ctx.llvm.declareGlobalVariable("$hstr\(name)", storage)
    ctx.llvm.setLinkage(.private, for: symbol)

    // Guarantee minimum alignment of 4 so that we can reserve low bits for tagging.
    let alignment = max(ctx.llvm.layout.preferredAlignment(of: storage), 4)
    ctx.llvm.setAlignment(alignment, for: symbol)

    let ones = iptr.unsafe[].constant(-1)
    let count = iptr.unsafe[].constant(payloadSize).v
    let initializer = ctx.llvm.structConstant(
      of: storage, aggregating: [ones.v, count, count, payload.v])
    ctx.llvm.setInitializer(initializer, for: symbol)
    ctx.llvm.setGlobalConstant(true, for: symbol)

    let v = ctx.llvm.constantPointerToInteger(bitPattern: symbol)
    let w = ctx.llvm.constantAdd(v, iptr.unsafe[].constant(0b11))
    ctx.strings[value] = w
    return w
  }

  /// Returns a pointer to the field at `index` relative to `record`, which is a pointer to storage
  /// for an instance of `recordTypeInHylo`.
  private mutating func insertGetFieldAddress(
    at index: Int, in record: LLVMValue, instanceOf recordTypeInHylo: AnyTypeIdentity,
    in ctx: inout FunctionGenerationContext
  ) -> LLVMValue {
    let m = metadata(recordTypeInHylo, in: &ctx.module)
    let i = m.layout.propertyToField[index]

    // If the property's been erased, the result is the address of the whole.
    if i < 0 { return record }

    // Otherwise, we compute it with getelementptr.
    let i32 = ctx.module.llvm.i32
    let indices = [i32.unsafe[].constant(0).v, i32.unsafe[].constant(i).v]
    let address = ctx.module.llvm.insertGetElementPointerInBounds(
      of: record, typed: m.llvm, indices: indices, at: ctx.insertionPoint!)
    return address.v
  }

  /// Returns the LLVM values corresponding to `xs`, which are instances of `t`, loaded in memory.
  ///
  /// `xs` is an array of IR values denoting places of type `t`, which are defined in the current
  /// context. This method inserts a load for each of these values in the compiled function.
  private mutating func insertLoad(
    _ xs: [FrontEnd.IRValue], instancesOf t: MachineType.ID,
    in ctx: inout FunctionGenerationContext
  ) -> [LLVMValue] {
    let m = metadata(t, in: &ctx.module)
    return xs.map { (x) in
      insertLoad(ctx.value[x]!, instanceOf: m.llvm, in: &ctx)
    }
  }

  /// Returns the LLVM values corresponding to `xs`, which are instances of `t`, loaded in memory.
  ///
  /// `xs` is an array of IR values denoting places of type `t`, which are defined in the current
  /// context. This method inserts a load for each of these values in the compiled function.
  private mutating func insertLoad<T: Collection<FrontEnd.IRValue>>(
    _ xs: T, instancesOf t: MachineType.ID,
    in ctx: inout FunctionGenerationContext
  ) -> [LLVMValue] {
    let m = metadata(t, in: &ctx.module)
    return xs.map { (x) in
      insertLoad(ctx.value[x]!, instanceOf: m.llvm, in: &ctx)
    }
  }

  /// Returns the instance stored at `x`, which is an instance of `t`, loaded in memory.
  private mutating func insertLoad(
    _ x: LLVMValue, instanceOf t: LLVMType,
    in ctx: inout FunctionGenerationContext
  ) -> LLVMValue {
    ctx.module.llvm.insertLoad(t, from: x, at: ctx.insertionPoint!).v
  }

  /// Returns the size of a type witnessed by `witness`, which is a pointer to the start of a type
  /// witness stored in memory.
  private mutating func insertLoadTypeSize(
    from witness: LLVMValue, in ctx: inout FunctionGenerationContext
  ) -> LLVMValue {
    let x0 = ctx.module.llvm.insertLoad(
      ctx.module.llvm.i64, from: witness, at: ctx.insertionPoint!)
    let x1 = ctx.module.llvm.insertAShr(
      x0, ctx.module.llvm.i64.unsafe[].constant(16), at: ctx.insertionPoint!)
    return x1.v
  }

  /// Returns the representations of `arguments`, which are passed to `callee`, in LLVM IR.
  ///
  /// The result contains a LLVM IR value for each non-erased parameter of the callee, computed
  /// using `codegen(_:in:)`. Arguments passed by value are loaded from memory whereas no further
  /// transformation is applied on arguments passed by reference.
  private mutating func insertArguments<T: Collection<FrontEnd.IRValue>>(
    _ arguments: T, mappedWith mapping: Prototype.Mapping,
    in ctx: inout FunctionGenerationContext
  ) -> [LLVMValue] {
    var actual: [LLVMValue] = []
    for (p, a) in zip(mapping.inputs, arguments) {
      let l = codegen(a, in: &ctx)
      switch p.convention {
      case .erased:
        continue
      case .byValue:
        let x = ctx.module.llvm.insertLoad(p.type.llvm, from: l, at: ctx.insertionPoint!)
        // TODO: alignment
        actual.append(x.v)
      case .byReference:
        actual.append(l)
      }
    }
    return actual
  }

  /// Generates LLVM IR code for applying `callee` to `xs`, writing the result of the call to the
  /// storage represented by `result`.
  private mutating func insertCall(
    _ callee: FunctionMetadata, with xs: consuming [LLVMValue],
    writingResultTo result: FrontEnd.IRValue,
    in ctx: inout FunctionGenerationContext
  ) {
    insertCall(
      callee.value, describedBy: callee.prototype, with: xs,
      writingResultTo: result, in: &ctx)
  }

  /// Generates LLVM IR code for applying `callee`, which is described by `shape`, to `xs`, writing
  /// the result of the call to the storage represented by `result`.
  private mutating func insertCall<F: SwiftyLLVM.IRValue>(
    _ callee: F.UnsafeReference, describedBy shape: Prototype, with xs: consuming [LLVMValue],
    writingResultTo result: FrontEnd.IRValue,
    in ctx: inout FunctionGenerationContext
  ) {
    switch shape.mapping.output!.convention {
    case .erased:
      _ = ctx.module.llvm.insertCall(
        callee.v, typed: shape.signature.t, on: xs, at: ctx.insertionPoint!)

    case .byValue:
      let o = codegen(result, in: &ctx)
      let x = ctx.module.llvm.insertCall(
        callee.v, typed: shape.signature.t, on: xs, at: ctx.insertionPoint!)
      ctx.module.llvm.insertStore(x, to: o, at: ctx.insertionPoint!)
      // TODO: Alignment

    case .byReference:
      xs.append(codegen(result, in: &ctx))
      _ = ctx.module.llvm.insertCall(
        callee.v, typed: shape.signature.t, on: xs, at: ctx.insertionPoint!)
    }
  }

  /// Generates LLVM IR code for applying `callee`, which is an integer predicate, to `xs`.
  private mutating func insertCallBuiltinPredicate(
    _ callee: FrontEnd.IntegerPredicate, for integer: MachineType.ID, with xs: [FrontEnd.IRValue],
    in ctx: inout FunctionGenerationContext
  ) -> LLVMValue {
    let loaded = insertLoad(xs, instancesOf: integer, in: &ctx)
    let result = ctx.module.llvm.insertIntegerComparison(
      .init(callee), loaded[0], loaded[1], at: ctx.insertionPoint!)
    return result.v
  }

  /// Generates LLVM IR for applying `callee`, which is the name of a function in the family of
  /// `llvm.x.with.overflow`, to `xs`.
  ///
  /// - Requires: `xs` is a list of pointers to the actual operands.
  private mutating func insertCallBuiltinBinaryWithOverflow(
    _ callee: IntrinsicFunction.Name, for integer: MachineType.ID, with xs: [FrontEnd.IRValue],
    in ctx: inout FunctionGenerationContext
  ) -> LLVMValue {
    let bool = types.demand(MachineType.i(1))
    let pair = types.demand(Tuple([integer.erased, bool.erased]))

    let m = metadata(integer, in: &ctx.module)
    let n = metadata(pair, in: &ctx.module)
    let f = ctx.module.llvm.intrinsic(named: callee, for: [m.llvm])!

    // Apply the intrinsic.
    let loaded = insertLoad(xs, instancesOf: integer, in: &ctx)
    let result = ctx.module.llvm.insertCall(f, on: loaded, at: ctx.insertionPoint!)

    // Unpack the tuple returned by the intrinsic and re-pack it with Hylo's layout.
    var adapted = ctx.module.llvm.poisonValue(of: n.llvm).v
    let x0 = ctx.module.llvm.insertExtractValue(from: result, at: 0, at: ctx.insertionPoint!)
    adapted = ctx.module.llvm.insertInsertValue(
      x0, at: n.layout.propertyToField[0], into: adapted, at: ctx.insertionPoint!).v
    let x1 = ctx.module.llvm.insertExtractValue(from: result, at: 1, at: ctx.insertionPoint!)
    adapted = ctx.module.llvm.insertInsertValue(
      x1, at: n.layout.propertyToField[1], into: adapted, at: ctx.insertionPoint!).v

    return adapted
  }

  /// Generates LLVM IR for performing an atomic `cmpxchg` with the given properties.
  ///
  /// The first element of `operands` is the address of the value to exchange. The next two
  /// elements are the expected and desired values, respectively.
  private mutating func insertCompareExchange(
    operands: [FrontEnd.IRValue], type t: MachineType.ID,
    weak: Bool,
    successOrdering: SwiftyLLVM.AtomicOrdering,
    failureOrdering: SwiftyLLVM.AtomicOrdering,
    in ctx: inout FunctionGenerationContext
  ) -> LLVMValue {
    let a = insertLoad(ctx.value[operands[0]]!, instanceOf: ctx.module.llvm.ptr.t, in: &ctx)
    let x = insertLoad(operands[1...], instancesOf: t, in: &ctx)
    let result = ctx.module.llvm.insertAtomicCmpXchg(
      a, old: x[0], new: x[1],
      successOrdering: successOrdering, failureOrdering: failureOrdering,
      weak: weak, singleThread: false, at: ctx.insertionPoint!)

    let bool = types.demand(MachineType.i(1))
    let pair = types.demand(Tuple([t.erased, bool.erased]))
    let n = metadata(pair, in: &ctx.module)

    // Unpack the tuple returned by the instruction and re-pack it with Hylo's layout.
    var adapted = ctx.module.llvm.poisonValue(of: n.llvm).v
    let x0 = ctx.module.llvm.insertExtractValue(from: result, at: 0, at: ctx.insertionPoint!)
    adapted = ctx.module.llvm.insertInsertValue(
      x0, at: n.layout.propertyToField[0], into: adapted, at: ctx.insertionPoint!).v
    let x1 = ctx.module.llvm.insertExtractValue(from: result, at: 1, at: ctx.insertionPoint!)
    adapted = ctx.module.llvm.insertInsertValue(
      x1, at: n.layout.propertyToField[1], into: adapted, at: ctx.insertionPoint!).v

    return adapted
  }

  /// Generates LLVM IR for applying the standard library function `callee` to the `xs`.
  ///
  /// - Requires: No input argument is erased or passed by reference.
  private mutating func insertCallStandardLibraryFunction(
    _ callee: Program.StandardLibraryEntity, with xs: consuming [LLVMValue],
    at p: borrowing InsertionPoint,
    in f: Function.UnsafeReference,
    in ctx: inout ModuleGenerationContext
  ) -> LLVMValue {
    let function = demandStandardLibraryFunction(callee, in: &ctx)
    precondition(function.prototype.mapping.inputs.count == xs.count)

    let s = function.prototype.signature
    for (i, parameter) in function.prototype.mapping.inputs.enumerated() {
      precondition(parameter.convention == .byValue(i))
      let v = ctx.llvm.poisonValue(of: s.unsafe[].parameters[i])
      xs[i] = ctx.llvm.insertInsertValue(xs[i], at: 0, into: v, at: p).v
    }

    switch function.prototype.mapping.output!.convention {
    case .erased, .byValue:
      // Non-erased results define a register.
      return ctx.llvm.insertCall(function.value, on: xs, at: p).v

    case .byReference:
      // Allocate memory for the result, which is returned by reference.
      let t = function.prototype.mapping.output!.type
      let r = ctx.llvm.insertAlloca(t.llvm, atEntryOf: f)
      ctx.llvm.setAlignment(t.layout.alignment.bytes, for: r)
      xs.append(r.v)
      _ = ctx.llvm.insertCall(function.value, on: xs, at: p).v
      return ctx.llvm.insertLoad(t.llvm, from: r, at: p).v
    }
  }

  /// Generates the LLVM IR for returning from the function being compiled.
  private func insertReturn(in ctx: inout FunctionGenerationContext) {
    let p = ctx.module.functionMetadata[ctx.ir.name]!.prototype.mapping.output!

    switch p.convention {
    case .erased, .byReference:
      ctx.module.llvm.insertReturn(at: ctx.insertionPoint!)

    case .byValue:
      let x = ctx.value[ctx.ir.returnRegister!]!
      let y = ctx.module.llvm.insertLoad(p.type.llvm, from: x, at: ctx.insertionPoint!)
      // TODO: alignment
      ctx.module.llvm.insertReturn(y, at: ctx.insertionPoint!)
    }
  }

  /// Generates the LLVM IR computing the base address of the buffer containing the offsets of the
  /// record type witnessed by `typeWitness`.
  private mutating func insertGetRecordOffsets(
    _ typeWitness: LLVMValue, at p: borrowing InsertionPoint, in ctx: inout ModuleGenerationContext
  ) -> LLVMValue {
    let headerSize = ctx.llvm.layout.storageSize(of: ctx.typeWitnessHeader)
    let memberOffsets = ctx.llvm.insertGetElementPointerInBounds(
      of: typeWitness, typed: ctx.llvm.i8, indices: [headerSize], indexType: ctx.llvm.i32, at: p)
    return memberOffsets.v
  }

  /// Returns a witness of `t` or a closure constructing one, using `witnesses` as a cache.
  ///
  /// Let `(w0, e0)` be a return value. If `e0` is `true`, then `w0` is a an instance of `ptr`
  /// referring to a witness of `t`. If `e` is `false`, then `w` is an instance of `iptr` encoding
  /// a tagged pointer to either a witness of `t` or a closure computing one. The tag is stored in
  /// the lowest bit of `w`, which is set iff `w` refers to a closure.
  ///
  /// A closures is expressed as a tuple `(c, s)`, where `c` is a pointer to another type witness
  /// constructor and `n` is the size the witnesses that `c` initializes, followed by a tail buffer
  /// containing the arguments that should be passed to `c`. These arguments are represented as
  /// tagged pointer using the same encoding as the results of this method.
  ///
  /// `witnesses` is a table mapping a type to a pair `(w1, e1)` having the same encoding as the
  /// results of this method. This table is extended whenever `t` is not already assigned.
  private mutating func insertMaybeLazyTypeWitness(
    _ t: AnyTypeIdentity,
    reusing witnesses: inout [AnyTypeIdentity: (LLVMValue, knownEvaluated: Bool)],
    at p: borrowing InsertionPoint,
    in f: Function.UnsafeReference,
    in ctx: inout ModuleGenerationContext
  ) -> (value: LLVMValue, knownEvaluated: Bool) {
    // Trivial if the type is in cache.
    if let w = witnesses[t] { return w }

    // If the type is closed, we can demand a global type witness.
    let ps = types.parameters(freeIn: t)
    if ps.isEmpty {
      let x0 = demandGlobalTypeWitness(t, in: &ctx).v
      witnesses[t] = (x0, true)
      return (x0, true)
    }

    // Otherwise, we have to construct a lazy value.
    assert(types.tag(of: t) != GenericParameter.self, "unexpected free type parameter")
    let int = ctx.llvm.iptr
    let closure = ctx.llvm.structType(
      Array(ctx.llvm.functionPointer.t, prependedTo: repeatElement(int.t, count: ps.count + 1)))
    let w = ctx.llvm.insertAlloca(closure, atEntryOf: f)
    ctx.llvm.setAlignment(max(2, ctx.llvm.layout.preferredAlignment(of: closure)), for: w)

    // Initialize the constructor.
    var v = ctx.llvm.poisonValue(of: closure).v
    let u = types.constructor(binding: ps, in: t)
    let c = demandTypeWitnessConstructor(u, in: &ctx)
    v = ctx.llvm.insertInsertValue(c, at: 0, into: v, at: p).v

    // Initialize the arguments.
    let witnessType = rawType(witnessOf: types[u].head, in: &ctx)
    let witnessSize = ctx.llvm.layout.storageSize(of: witnessType)
    v = ctx.llvm.insertInsertValue(int.unsafe[].constant(witnessSize), at: 1, into: v, at: p).v
    for (i, parameter) in ps.enumerated() {
      let argument = insertMaybeLazyTypeWitness(
        parameter.erased, reusing: &witnesses, at: p, in: f, in: &ctx)

      // Wrap the argument in an `Either<ptr, int>` box if necessary.
      if argument.knownEvaluated {
        let a = ctx.llvm.insertPtrToInt(argument.value, to: int, at: p)
        v = ctx.llvm.insertInsertValue(a.v, at: i + 2, into: v, at: p).v
      } else {
        v = ctx.llvm.insertInsertValue(argument.value, at: i + 2, into: v, at: p).v
      }
    }

    ctx.llvm.insertStore(v, to: w, at: p)
    let x0 = ctx.llvm.insertPtrToInt(w, to: int, at: p)
    let x1 = ctx.llvm.insertBitwiseOr(x0, int.unsafe[].constant(1), at: p).v
    witnesses[t] = (x1, false)
    return (x1, false)
  }

  /// Generates LLVM IR building a witness of `t`, using `witnesses` as a cache.
  ///
  /// This method calls `insertMaybeLazyTypeWitness(_:reusing:at:at:in:s)` to create the witness
  /// being returned, generating the necessary code to apply possibly lazy values. The result is
  /// cached in `witnesses` so that the next call this method with the same `t` is guaranteed to
  /// reuse the code that may have been generated the first time.
  private mutating func insertTypeWitness(
    _ t: AnyTypeIdentity,
    reusing witnesses: inout [AnyTypeIdentity: (LLVMValue, knownEvaluated: Bool)],
    at p: inout InsertionPoint,
    in f: Function.UnsafeReference,
    in ctx: inout ModuleGenerationContext
  ) -> LLVMValue {
    // Get the witness of `t`.
    let argument = insertMaybeLazyTypeWitness(t, reusing: &witnesses, at: p, in: f, in: &ctx)

    // Trivial if the argument is known to have been evaluated already.
    if argument.knownEvaluated {
      return argument.value
    }

    // Otherwise, we must check at run-time and compute the argument's value if necessary.
    let done = ctx.llvm.appendBlock(to: f)
    let lazy = ctx.llvm.appendBlock(to: f)
    let conclusion = ctx.llvm.appendBlock(to: f)

    let fun = ctx.llvm.functionPointer
    let int = ctx.llvm.iptr
    let i32 = ctx.llvm.i32

    // The least significant bit of the argument is a tag.
    let isLazy = ctx.llvm.insertTrunc(argument.value, to: ctx.llvm.i1, at: p)
    ctx.llvm.insertCondBr(if: isLazy, then: lazy, else: done, at: p)

    // The argument is a pointer to a type witness.
    p = ctx.llvm.endOf(done)
    let w0 = ctx.llvm.insertIntToPtr(argument.value, at: p)
    ctx.llvm.insertBr(to: conclusion, at: p)

    // The argument is a pointer to a closure that should be applied.
    p = ctx.llvm.endOf(lazy)
    let argumentSansTag = ctx.llvm.insertSub(
      overflow: .nsw, argument.value, int.unsafe[].constant(1), at: p)
    let pointerToClosure = ctx.llvm.insertIntToPtr(argumentSansTag, at: p)
    let constructor = ctx.llvm.insertLoad(fun, from: pointerToClosure, at: p)

    // Allocate the witness to initialize.
    let pointerToWitnessSize = ctx.llvm.insertGetElementPointerInBounds(
      of: pointerToClosure, typed: ctx.llvm.i8,
      indices: [ctx.llvm.layout.storageSize(of: fun)], indexType: i32, at: p)
    let witnessSize = ctx.llvm.insertLoad(int, from: pointerToWitnessSize, at: p)
    let w1 = ctx.llvm.insertAlloca(arrayOf: witnessSize, ctx.llvm.i8, at: p)
    ctx.llvm.setAlignment(ctx.typeWitnessAlignment().bytes, for: w1)

    // Apply the constructor to initialize the witness.
    let arguments = ctx.llvm.insertGetElementPointerInBounds(
      of: pointerToWitnessSize, typed: int, indices: [1], indexType: i32, at: p)
    _ = ctx.llvm.insertCall(
      constructor.v, typed: ctx.typeWitnessConstructor.t, on: [w1.v, arguments.v], at: p)
    ctx.llvm.insertBr(to: conclusion, at: p)

    // The result comes from either the `done` branch, in which case it is simply the result of
    // converting the payload to a pointer, or the `lazy` branch, in which case it is an alloca
    // that has been initialized by applying a closure.
    p = ctx.llvm.endOf(conclusion)
    let result = ctx.llvm.insertPhi(ctx.llvm.ptr, merging: [(w0.v, done), (w1.v, lazy)], at: p).v

    witnesses[t] = (result, true)
    return result
  }

  /// Generates the LLVM IR allocating a temporary array of `t` initializes with `xs`.
  ///
  /// The array is allocated in the function's entry.
  private mutating func insertTemporaryArray<T: SwiftyLLVM.IRType>(
    of t: T.UnsafeReference, initializedWith xs: [LLVMValue],
    in ctx: inout FunctionGenerationContext
  ) -> LLVMValue {
    // No need to allocate anything if the array is empty.
    if xs.isEmpty { return ctx.module.llvm.ptr.unsafe[].null }

    // If there is a single element, store it in a simple alloca.
    else if let x = xs.uniqueElement {
      let s = ctx.module.llvm.insertAlloca(t, atEntryOf: ctx.result.value)
      ctx.module.llvm.insertStore(x, to: s, at: ctx.insertionPoint!)
      return s.v
    }

    // Otherwise, create a temporary buffer and initializes its contents.
    else {
      let a = ctx.module.llvm.arrayType(xs.count, t)
      let s = ctx.module.llvm.insertAlloca(a, atEntryOf: ctx.result.value)
      var v = ctx.module.llvm.poisonValue(of: a).v
      for (i, x) in xs.enumerated() {
        v = ctx.module.llvm.insertInsertValue(x, at: i, into: v, at: ctx.insertionPoint!).v
      }
      ctx.module.llvm.insertStore(v, to: s, at: ctx.insertionPoint!)
      return s.v
    }
  }

  /// Inserts a call to the `llvm.trap` intrinsic.
  private func insertTrap(in ctx: inout FunctionGenerationContext) {
    let f = ctx.module.llvm.intrinsic(named: IntrinsicFunction.llvm.trap, for: [])!
    _ = ctx.module.llvm.insertCall(f, on: [], at: ctx.insertionPoint!)
  }

  /// Defines a "main" function calling `f`, which is the module's entry point.
  ///
  /// This method creates a function named "main" acting as a program entry point. This function
  /// wraps a call to `f`, which represents the entry point of an executable Hylo module, and
  /// returns the exit status of the program.
  ///
  /// `f` is a function linked privately in the module, taking no parameter and returning either
  /// `Hylo.Int32` or `Hylo.Void`. In the former case, the main function returns the result of `f`.
  /// Otherwise, it returns 0. Note that `f` may terminate the execution of the program before
  /// returning to the main function (e.g., due to a trap).
  private mutating func defineMain(
    calling f: FunctionMetadata, in ctx: inout ModuleGenerationContext
  ) {
    let i32 = ctx.llvm.i32
    let m = ctx.llvm.declareFunction("main", ctx.llvm.functionType(from: [], to: i32.t))
    let e = ctx.llvm.appendBlock(to: m)
    let p = ctx.llvm.endOf(e)
    let r = ctx.llvm.insertCall(f.value, on: [], at: p)

    // `f` returns an exit status iff its return type has a non-zero size, in which case we can
    // assume it is an instance of `Hylo.Int32`.
    if f.prototype.mapping.output!.type.layout.size != 0 {
      let v = ctx.llvm.insertExtractValue(from: r, at: 0, at: p)
      ctx.llvm.insertReturn(v, at: p)
    } else {
      ctx.llvm.insertReturn(i32.unsafe[].zero, at: p)
    }
  }

  /// Defines the calling convention adopting thunk if `f` is annotated with `@extern_c_indirect`.
  private mutating func defineIndirectToHyloThunkIfNeeded(
    in f: IRFunction.ID, in ctx: inout ModuleGenerationContext
  ) {
    if case .lowered(let d) = self[ctx.hylo].ir[f].name, d.module == ctx.hylo,
      let foreign = externCName(of: d)
    {
      defineIndirectToHyloThunk(calling: foreign, in: f, in: &ctx)
    }
  }

  /// Defines a thunk representing a Hylo function that calls the C function `foreign` having
  /// indirect C calling convention.
  ///
  /// - Seealso: Docs/ABI.md
  private mutating func defineIndirectToHyloThunk(
    calling foreign: String, in f: IRFunction.ID, in ctx: inout ModuleGenerationContext
  ) {
    if !ctx.compiled.insert(f).inserted { return }

    let m = demandFunction(f, in: &ctx)
    let e = ctx.llvm.appendBlock(to: m.value)
    let p = ctx.llvm.endOf(e)

    // Take the address of each non-erased parameter.
    var arguments: [LLVMValue] = []
    for input in m.prototype.mapping.inputs {
      switch input.convention {
      case .erased:
        if case .lowered(let d) = self[ctx.hylo].ir[f].name {
          self[ctx.hylo].addDiagnostic(.init(.error,
            "zero-sized types have no counterpart in C.", at: spanForDiagnostic(about: d)))
        } else {
          unreachable("@extern_c_indirect must have been lowered directly from a declaration")
        }

      case .byValue(let j):
        let x = ctx.llvm.insertAlloca(input.type.llvm, at: p)
        ctx.llvm.setAlignment(input.type.layout.alignment.bytes, for: x)
        ctx.llvm.insertStore(m.value.unsafe[].parameters[j], to: x, at: p)
        arguments.append(x.v)

      case .byReference(let j):
        arguments.append(m.value.unsafe[].parameters[j].v)
      }
    }

    // The C function accepts a trailing pointer to the storage receiving the result
    // unless zero-sized.
    let output = m.prototype.mapping.output!
    var spilledResultPlace: LLVMValue? = nil
    switch output.convention {
    case .erased: break
    case .byValue:
      let x = ctx.llvm.insertAlloca(output.type.llvm, at: p)
      ctx.llvm.setAlignment(output.type.layout.alignment.bytes, for: x)
      spilledResultPlace = x.v
      arguments.append(x.v)

    case .byReference(let j):
      arguments.append(m.value.unsafe[].parameters[j].v)
    }

    // Declare and apply the C function.
    let t = ctx.llvm.functionType(from: .init(repeating: ctx.llvm.ptr.t, count: arguments.count))
    let c = ctx.llvm.declareFunction(foreign, t)
    _ = ctx.llvm.insertCall(c, on: arguments, at: p)

    if let r = spilledResultPlace {
      let v = ctx.llvm.insertLoad(output.type.llvm, from: r, at: p)
      ctx.llvm.insertReturn(v, at: p)
    } else {
      ctx.llvm.insertReturn(at: p)
    }
  }

  /// Returns the representation of `v` in LLVM IR.
  private mutating func codegen(
    _ v: FrontEnd.IRValue, in ctx: inout FunctionGenerationContext
  ) -> LLVMValue {
    switch v {
    case .parameter, .register:
      return ctx.value[v]!
    case .integer(let n, let t):
      return codegen(integer: n, instanceOf: t, in: &ctx.module)
    case .floatingPoint(let literal, let t):
      return codegen(floatingPoint: literal, instanceOf: t, in: &ctx.module)
    case .function(let n, _):
      return demandFunction(named: n, in: &ctx.module).value.v
    default:
      fatalError("no LLVM representation of the Hylo value '\(show(v))'")
    }
  }

  /// Returns a LLVM IR constant equivalent to `n`, which is an instance of an integer type `t`.
  private mutating func codegen(
    integer n: BigInt, instanceOf t: MachineType.ID, in ctx: inout ModuleGenerationContext
  ) -> LLVMValue {
    let u = metadata(t, in: &ctx)
    let t = IntegerType.UnsafeReference(u.llvm)!
    if n == 0 {
      return t.unsafe[].zero.v
    } else {
      return t.unsafe[].constant(words: n.words.map(UInt64.init(_:))).v
    }
  }

  /// Returns a LLVM IR constant equivalent to `literal`, which is the textual representation of
  /// an instance of a floating-point type `t`.
  private mutating func codegen(
    floatingPoint literal: String, instanceOf t: MachineType.ID,
    in ctx: inout ModuleGenerationContext
  ) -> LLVMValue {
    let u = metadata(t, in: &ctx)
    let t = FloatingPointType.UnsafeReference(u.llvm)!
    return t.unsafe[].constant(parsing: literal).v
  }

  /// Returns the LLVM type corresponding to the Hylo type `t`, using `compute` to determine its
  /// properties if necessary.
  ///
  /// `compute` accepts projections of this method's arguments along with the mangled name of `t`,
  /// and it returns the metadata of `t`. This result is memoized and returned for all subsequent
  /// calls to this method with the same type and ctx.
  private mutating func metadata<T: TypeIdentity>(
    _ t: T, in ctx: inout ModuleGenerationContext,
    computedWith compute: (inout Self, inout ModuleGenerationContext, T, String) -> TypeMetadata
  ) -> TypeMetadata {
    let n = mangled(t)
    if let memoized = ctx.typeMetadata[n] {
      return memoized
    } else {
      let result = compute(&self, &ctx, t, n)
      ctx.typeMetadata[n] = result
      return result
    }
  }

  /// Returns the LLVM type corresponding of the Hylo type `t`.
  internal mutating func metadata(
    _ t: AnyTypeIdentity, in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    switch types.tag(of: t) {
    case Arrow.self:
      metadata(types.castUnchecked(t, to: Arrow.self), in: &ctx)
    case Enum.self:
      metadata(types.castUnchecked(t, to: Enum.self), in: &ctx)
    case GenericParameter.self:
      ctx.opaqueTypeMetadata
    case MachineType.self:
      metadata(types.castUnchecked(t, to: MachineType.self), in: &ctx)
    case Metatype.self:
      // A metatype is represented by a witness of its inhabitant type.
      ctx.opaqueTypeMetadata
    case Struct.self:
      metadata(types.castUnchecked(t, to: Struct.self), in: &ctx)
    case Tuple.self:
      metadata(types.castUnchecked(t, to: Tuple.self), in: &ctx)
    case TypeApplication.self:
      metadata(types.castUnchecked(t, to: TypeApplication.self), in: &ctx)
    case UniversalType.self:
      metadata(types.castUnchecked(t, to: UniversalType.self), in: &ctx)
    default:
      unimplemented("no LLVM representation of the type '\(show(t))'")
    }
  }

  /// Returns the LLVM type representation of the Hylo type `t`.
  private mutating func metadata(
    _ t: Arrow.ID, in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    metadata(t, in: &ctx) { (program, ctx, t, n) in
      let v = ctx.llvm.functionPointer.t
      let s = ctx.llvm.layout.storageSize(of: v)
      let a = Alignment(bytes: ctx.llvm.layout.preferredAlignment(of: v))
      let l = ConcreteLayout(fields: [], propertyToField: [], size: .fixed(s), alignment: a)
      return TypeMetadata(llvm: v, layout: l)
    }
  }

  /// Returns the LLVM type representation of the Hylo type `t`.
  private mutating func metadata(
    _ t: Enum.ID, in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    // Is there a raw representation?
    if self[types[t].declaration].representation != nil {
      unimplemented("enum raw representation")
    }

    let cases = storage(of: t.erased, visibleFrom: ctx.hylo)!
    return metadata(t, in: &ctx) { (program, ctx, t, n) in
      program.metadata(enum: n, cases: cases, in: &ctx)
    }
  }

  /// Returns the LLVM type representation of the Hylo type `t`.
  private mutating func metadata(
    _ t: MachineType.ID, in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    metadata(t, in: &ctx) { (program, ctx, t, n) in
      let v = switch program.types[t] {
      case .i(let width):
        ctx.llvm.integerType(Int(width)).t
      case .word:
        ctx.llvm.iptr.t
      case .float16:
        ctx.llvm.half.t
      case .float32:
        ctx.llvm.float.t
      case .float64:
        ctx.llvm.double.t
      case .float128:
        ctx.llvm.fp128.t
      case .ptr:
        ctx.llvm.ptr.t
      }

      let s = ctx.llvm.layout.storageSize(of: v)
      let a = Alignment(bytes: ctx.llvm.layout.preferredAlignment(of: v))
      let l = ConcreteLayout(fields: [], propertyToField: [], size: .fixed(s), alignment: a)
      return TypeMetadata(llvm: v, layout: l)
    }
  }

  /// Returns the LLVM type representation of the Hylo type `t`.
  private mutating func metadata(
    _ t: Struct.ID, in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    metadata(t, in: &ctx) { (program, ctx, t, n) in
      // TODO: Resilience
      let fields = program.fields(of: t.erased, visibleFrom: ctx.hylo)!
      return program.metadata(record: n, fields: fields, in: &ctx)
    }
  }

  /// Returns the LLVM type representation of the Hylo type `t`.
  private mutating func metadata(
    _ t: Tuple.ID, in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    metadata(t, in: &ctx) { (program, ctx, t, n) in
      let fields = Array(program.types[t])
      return program.metadata(record: n, fields: fields, in: &ctx)
    }
  }

  /// Returns the LLVM type representation of the Hylo type `t`.
  private mutating func metadata(
    _ t: TypeApplication.ID, in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    let base = types[t].abstraction

    switch types.tag(of: base) {
    case Enum.self:
      let cases = storage(of: t.erased, visibleFrom: ctx.hylo)!
      return metadata(t, in: &ctx) { (program, ctx, t, n) in
        program.metadata(enum: n, cases: cases, in: &ctx)
      }

    case Struct.self:
      let fields = fields(of: t.erased, visibleFrom: ctx.hylo)!
      return metadata(t, in: &ctx) { (program, ctx, t, n) in
        program.metadata(record: n, fields: fields, in: &ctx)
      }

    case Trait.self:
      // If `t` a conformance witness, its LLVM representation does not depend on type arguments.
      return metadata(conformanceTo: types.castUnchecked(base, to: Trait.self), in: &ctx)

    default:
      unimplemented("no LLVM representation of the type '\(show(t))'")
    }
  }

  /// Returns the LLVM type representation of the Hylo type `t`.
  private mutating func metadata(
    _ t: UniversalType.ID, in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    metadata(t, in: &ctx) { (program, ctx, t, n) in
      if t.erased == .never {
        return program.metadata(record: n, fields: [], in: &ctx)
      } else {
        unimplemented("no LLVM representation of the type '\(program.show(t))'")
      }
    }
  }

  /// Returns the LLVM type of a table witnessing the conformance of a type to `concept`.
  private mutating func metadata(
    conformanceTo concept: Trait.ID, in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    let d = types[concept].declaration
    let t = withTyper(typing: d.module, { (tp) in tp.typeOfTraitSelf(in: d) })

    return metadata(t, in: &ctx) { (program, ctx, _, n) in
      // Implementations of associated types and nested conformances are stored as object pointers.
      // Other implementations are stored as function pointers.
      let rs = program.requirements(of: concept)
      var fs: [LLVMType] = .init(minimumCapacity: rs.all.count)
      fs.append(ctx.llvm.ptr.t, count: rs.all.count - rs.members.count)
      fs.append(ctx.llvm.functionPointer.t, count: rs.members.count)

      let v = ctx.llvm.structType(named: n, fs)
      let a = ctx.dynamicAllocationAlignment()
      let l = ConcreteLayout(fields: [], propertyToField: [], size: .dynamic, alignment: a)
      return TypeMetadata(llvm: v, layout: l)
    }
  }

  /// Returns the LLVM type representation of a record type having the given name and fields iff
  /// none of these fields has a dynamic size.
  private mutating func metadata(
    record name: String, fields: [AnyTypeIdentity], in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    if let layout = record(fields: fields, in: &ctx) {
      let definition = ctx.llvm.structType(named: name, layout.fields, packed: true)
      assert(ctx.llvm.layout.storageSize(of: definition) <= layout.size.fixed!)
      assert(ctx.llvm.layout.abiAlignment(of: definition) <= layout.alignment.bytes)
      return TypeMetadata(llvm: definition, layout: layout)
    } else {
      return ctx.opaqueTypeMetadata
    }
  }

  /// Returns the LLVM type representation of a sum type having the given name and cases.
  private mutating func metadata(
    enum name: String, cases: [AnyTypeIdentity], in ctx: inout ModuleGenerationContext
  ) -> TypeMetadata {
    // Trivial if there are less than two cases.
    if cases.count <= 1 {
      return metadata(record: name, fields: Array(unwrapping: cases.uniqueElement), in: &ctx)
    }

    // Otherwise, construct a pair leading with the tag.
    let payload = payloadLayout(cases: cases, in: &ctx)

    // Determine the layout of the tag.
    assert(cases.count < UInt32.max, "too many enum cases")
    let tag = ctx.integerTypeToRepresent(count: cases.count)
    let tagSize = ctx.llvm.layout.storageSize(of: tag)
    let tagAlignment = Alignment(bytes: ctx.llvm.layout.preferredAlignment(of: tag))

    var fields: [LLVMType] = [
      tag.t,
      ctx.llvm.arrayType(payload.size.fixed ?? 0, ctx.llvm.i8).t
    ]

    // Add padding after the tag to satisfy the alignment of the payload if necessary.
    let offset = tagSize.roundedUp(toNearestMultipleOf: payload.alignment)
    if offset > tagSize {
      let padding = offset - tagSize
      fields.append(ctx.llvm.arrayType(padding, ctx.llvm.i8).t)
      fields.swapAt(1, 2)
    }

    let pair = ctx.llvm.structType(named: name, fields, packed: true)
    let layout = ConcreteLayout(
      fields: fields, propertyToField: [0, fields.count - 1],
      size: payload.size.fixed.map({ (s) in .fixed(offset + s) }) ?? .dynamic,
      alignment: max(payload.alignment, tagAlignment))
    return .init(llvm: pair, layout: layout)
  }

  /// Returns the layout of an enum with given cases.
  private mutating func payloadLayout(
    cases: [AnyTypeIdentity], in ctx: inout ModuleGenerationContext
  ) -> (size: ConcreteLayout.Footprint, alignment: Alignment) {
    var size: ConcreteLayout.Footprint = .fixed(0)
    var alignment: Alignment = .bytes(1)

    for c in cases {
      let m = metadata(c, in: &ctx)
      if let s = m.layout.size.fixed, let t = size.fixed {
        size = .fixed(max(s, t))
      } else {
        size = .dynamic
      }

      alignment = max(alignment, m.layout.alignment)
    }

    return (size, alignment)
  }

  /// Returns the layout of a record with given fields iff none of them has a dynamic size.
  private mutating func record(
    fields: [AnyTypeIdentity], in ctx: inout ModuleGenerationContext
  ) -> ConcreteLayout? {
    // Construct an array with the the members ordered according to decreasing alignment, then in
    // increasing declaration order.
    let rs = fields.map({ (u) in metadata(u, in: &ctx) })
    let ps = fields.indices.sorted { (a, b) in
      let lhs = rs[a].layout.alignment
      let rhs = rs[b].layout.alignment
      return (rhs < lhs) || ((lhs == rhs) && (a < b))
    }

    var elements: [LLVMType] = []
    var fieldToElement = Array(repeating: -1, count: rs.count)
    var size = 0

    for p in ps {
      // Bail out if there is a field with a dynamic size.
      guard let fieldSize = rs[p].layout.size.fixed else { return nil }
      // Skip the field if is zero-sized.
      guard fieldSize > 0 else { continue }

      // Compute the offset of the next property.
      let next = size.roundedUp(toNearestMultipleOf: rs[p].layout.alignment)

      // Add padding if necessary.
      if next != size {
        let padding = next - size
        elements.append(ctx.llvm.arrayType(padding, ctx.llvm.i8).t)
      }

      fieldToElement[p] = elements.count
      elements.append(rs[p].llvm)
      size = next + fieldSize
    }

    // 0-sized types have alignment 1.
    assert(ps.allSatisfy{ rs[$0].layout.size != 0 || rs[$0].layout.alignment == .bytes(1) })
    let a = ps.first.map({ (p) in rs[p].layout.alignment }) ?? Alignment.bytes(1)
    return ConcreteLayout(
      fields: elements, propertyToField: fieldToElement, size: .fixed(size), alignment: a)
  }

  /// Returns the LLVM IR type of the entity declared by `d`, which is a property of a record, used
  /// as an instance of `t`.
  private mutating func typeOfProperty(
    _ d: DeclarationIdentity, usedAsInstanceOf t: AnyTypeIdentity,
    in ctx: inout ModuleGenerationContext
  ) -> LLVMType {
    switch tag(of: d) {
    case FunctionDeclaration.self, VariantDeclaration.self:
      return ctx.llvm.functionPointer.t
    case ConformanceDeclaration.self:
      return ctx.llvm.ptr.t
    default:
      return metadata(t, in: &ctx).llvm
    }
  }

  /// Returns the LLVM type of a witness of `t`.
  ///
  /// The result describes storage capable of containing a type witness header, followed by a tail
  /// buffer encoding the stored member offsets iff that type is a record.
  private mutating func rawType(
    witnessOf t: AnyTypeIdentity, in ctx: inout ModuleGenerationContext
  ) -> LLVMType {
    let n = fields(of: t, visibleFrom: ctx.hylo)?.count ?? 0
    let offsetsSize = ctx.llvm.layout.storageSize(of: ctx.llvm.iptr) * n
    let witnessType = ctx.llvm.arrayType(
      ctx.llvm.layout.storageSize(of: ctx.typeWitnessHeader) + offsetsSize,
      ctx.llvm.i8)
    return witnessType.t
  }

}

extension SwiftyLLVM.IntegerPredicate {

  /// Creates an instance representing the same predicate as `other`.
  fileprivate init(_ other: FrontEnd.IntegerPredicate) {
    switch other {
    case .eq: self = .eq
    case .ne: self = .ne
    case .ugt: self = .ugt
    case .uge: self = .uge
    case .ult: self = .ult
    case .ule: self = .ule
    case .slt: self = .slt
    case .sge: self = .sge
    case .sgt: self = .sgt
    case .sle: self = .sle
    }
  }

}

extension FrontEnd.OverflowBehavior {

  /// The LLVM representation of `self`.
  fileprivate var llvm: SwiftyLLVM.OverflowBehavior {
    switch self {
    case .ignore: .ignore
    case .nuw: .nuw
    case .nsw: .nsw
    }
  }

}

extension FrontEnd.MathFlags {

  /// The LLVM representation of `self`.
  fileprivate var llvm: SwiftyLLVM.FastMathFlags {
    .init(rawValue: UInt32(rawValue))
  }

}

extension FrontEnd.FloatingPointPredicate {

  /// The LLVM representation of `self`.
  fileprivate var llvm: SwiftyLLVM.FloatingPointPredicate {
    switch self {
    case .alwaysFalse: .alwaysFalse
    case .alwaysTrue: .alwaysTrue
    case .oeq: .oeq
    case .one: .one
    case .ogt: .ogt
    case .oge: .oge
    case .olt: .olt
    case .ole: .ole
    case .ord: .ord
    case .ueq: .ueq
    case .une: .une
    case .ugt: .ugt
    case .uge: .uge
    case .ult: .ult
    case .ule: .ule
    case .uno: .uno
    }
  }

}

extension FrontEnd.AtomicOrdering {

  /// The LLVM representation of `self`.
  fileprivate var llvm: SwiftyLLVM.AtomicOrdering {
    switch self {
    case .relaxed: .monotonic
    case .acquire: .acquire
    case .release: .release
    case .acqrel: .acquireRelease
    case .seqcst: .sequentiallyConsistent
    }
  }

}

extension FrontEnd.ReadModifyWriteOperation {

  /// The LLVM representation of `self`.
  fileprivate var llvm: SwiftyLLVM.AtomicRMWBinOp {
    switch self {
    case .xchg: .xchg
    case .add: .add
    case .sub: .sub
    case .and: .and
    case .nand: .nand
    case .or: .or
    case .xor: .xor
    case .max: .max
    case .min: .min
    case .umax: .umax
    case .umin: .umin
    case .fadd: .fadd
    case .fsub: .fsub
    case .fmax: .fmax
    case .fmin: .fmin
    case .uincwrap: .uinc_wrap
    case .udecwrap: .udec_wrap
    case .usubcond: .usub_cond
    case .usubsat: .usub_sat
    }
  }

}
