import Archivist

/// A function in the `Builtin` module.
///
/// Built-in functions implement the basis operations on machine types such as `Builtin.i64`, and
/// are implemented by a single IR instruction.
///
/// Only a few built-in functions, such as `Builtin.address(of:)`, are truly generic. Others are
/// parameterized by a bounded selection of types and flags, resulting in a family *non-generic*
/// Hylo functions having the same base name. The full name of these functions is a concatenation
/// of the base name with the value of each parameter separated by underscores. For example,
/// `Builtin.add_i32` and `Builtin.add_i64` denote integer addition for 32-bit and 64-bit machine
/// integer values, respectively.
///
/// Some flags have default values (e.g., `OverflowBehavior.ignored`), which are omitted from
/// builtin function names. For example:
///
/// | Hylo spelling               | Swift representation     |
/// |:----------------------------|:-------------------------|
/// | `Builtin.add_i64`           | `.add(.ignored, .i(64))` |
/// | `Builtin.icmp_ne_i32`       | `.icmp(.ne, .i(32))`     |
/// | `Builtin.fmul_fast_float64` | `.fmul(.fast, .float64)` |
///
/// Most built-in functions have the same semantics as the LLVM instruction having the same base
/// name. Other cases have documentation describing their semantics and Hylo signature. Supported
/// LLVM operations include all arithmetic and comparison instructions on built-in integral and
/// floating-point numbers as well as conversions from and to these types.
@Archivable
public enum BuiltinFunction: Hashable, Sendable {

  // MARK: Functions unique to Hylo

  /// `Builtin.trap() -> Never`
  ///
  /// Stops the execution of the program by executing the `trap` instruction of the target.
  case trap

  /// `Builtin.address<T>(of v: let T) -> Builtin.ptr`
  ///
  /// Returns a pointer to the storage of the argument.
  ///
  /// The resulting pointer is dereferenceable only for the lifetime of the argument; additional
  /// measures may be needed to keep the argument alive during the pointer's use.
  case addressOf

  /// `Builtin.assume_[un]initialized<T>(x: auto T) -> Void
  ///
  /// Unsafely treats `x` as having been initialized or uninitialized.
  ///
  /// Applications of this function translate directly to an `assume_state` instruction. No access
  /// is formed on the argument, meaning that no precondition is checked on the initialization
  /// state of `x` before the instruction is applied.
  case assumeInitialized(Bool)

  /// `Builtin.trunc_or_zext_T_U(x: T) -> U`
  ///
  /// Returns `x` as an instance of `U`.
  ///
  /// This function is essentially an alias for either `trunc`, `zext`, or the identity depending
  /// on the widths of the source and target during code generation. The result is the application
  /// of one of the following operations, where `T` and `U` identify integer types (e.g., `i64`):
  ///
  /// - truncation if `T` is wider than `U`
  /// - zero-extension if `T` is narrower than `U`
  /// - identity if `T` is equal to `U`
  ///
  /// - Requires: The value of `x` must be representable as an instance of `U`.
  case truncateOrZeroExtend(MachineType.ID, MachineType.ID)

  /// `Builtin.trunc_or_sext_T_U(x: T) -> U`
  ///
  /// Returns `x` as an instance of `U`.
  ///
  /// This function is essentially an alias for either `trunc`, `sext`, or the identity depending
  /// on the widths of the source and target during code generation. The result is the application
  /// of one of the following operations, where `T` and `U` identify integer types (e.g., `i64`):
  ///
  /// - truncation if `T` is wider than `U`
  /// - sign-extension if `T` is narrower than `U`
  /// - identity if `T` is equal to `U`
  ///
  /// - Requires: The value of `x` must be representable as an instance of `U`.
  case truncateOrSignExtend(MachineType.ID, MachineType.ID)

  // MARK: Functions with a counterpart LLVM instruction.

  case alloca(MachineType.ID)

  case add(OverflowBehavior, MachineType.ID)

  case sub(OverflowBehavior, MachineType.ID)

  case mul(OverflowBehavior, MachineType.ID)

  case udiv(exact: Bool, MachineType.ID)

  case sdiv(exact: Bool, MachineType.ID)

  case urem(MachineType.ID)

  case srem(MachineType.ID)

  case shl(MachineType.ID)

  case ashr(MachineType.ID)

  case lshr(MachineType.ID)

  case and(MachineType.ID)

  case or(MachineType.ID)

  case xor(MachineType.ID)

  /// In LLVM: `sadd.with.overflow`
  case signedAdditionWithOverflow(MachineType.ID)

  /// In LLVM: `uadd.with.overflow`
  case unsignedAdditionWithOverflow(MachineType.ID)

  /// In LLVM: `ssub.with.overflow`
  case signedSubtractionWithOverflow(MachineType.ID)

  /// In LLVM: `usub.with.overflow`
  case unsignedSubtractionWithOverflow(MachineType.ID)

  /// In LLVM: `smul.with.overflow`
  case signedMultiplicationWithOverflow(MachineType.ID)

  /// In LLVM: `umul.with.overflow`
  case unsignedMultiplicationWithOverflow(MachineType.ID)

  case icmp(IntegerPredicate, MachineType.ID)

  case trunc(MachineType.ID, MachineType.ID)

  case zext(MachineType.ID, MachineType.ID)

  case sext(MachineType.ID, MachineType.ID)

  case uitofp(MachineType.ID, MachineType.ID)

  case sitofp(MachineType.ID, MachineType.ID)

  case inttoptr

  case ptrtoint

  /// In LLVM: `fadd`.
  case fadd(MathFlags, MachineType.ID)

  /// In LLVM: `fsub`.
  case fsub(MathFlags, MachineType.ID)

  /// In LLVM: `fmul`.
  case fmul(MathFlags, MachineType.ID)

  /// In LLVM: `fdiv`.
  case fdiv(MathFlags, MachineType.ID)

  /// In LLVM: `frem`.
  case frem(MathFlags, MachineType.ID)

  /// In LLVM: `fcmp`.
  case fcmp(MathFlags, FloatingPointPredicate, MachineType.ID)

  /// In LLVM: `fptrunc .. to`.
  case fptrunc(MachineType.ID, MachineType.ID)

  /// In LLVM: `fpext .. to`.
  case fpext(MachineType.ID, MachineType.ID)

  /// In LLVM: `fptoui`.
  case fptoui(MachineType.ID, MachineType.ID)

  /// In LLVM: `fptosi`.
  case fptosi(MachineType.ID, MachineType.ID)

  case ctpop(MachineType.ID)

  case ctlz(MachineType.ID)

  case cttz(MachineType.ID)

  case zeroinitializer(MachineType.ID)

  /// In LLVM: `getelementptr` on a base of type `i8`, with the `inbounds` attribute iff `inBounds`
  /// is `true`.
  ///
  /// The offset is added with wrapping two's-complement arithmetic, but accessing memory through
  /// the result is undefined unless it points into the allocation of the base. Moreover, if
  /// `inBounds` is `true`, the result is a poison value unless it points within, or just past the
  /// end of, that allocation.
  case advancedByBytes(byteOffset: MachineType.ID, inBounds: Bool)

  /// In LLVM: `atomicrmw`.
  ///
  /// Note that operations are spelled without a separating `_`. For example, `atomicrmw uinc_wrap`
  /// is spelled `atomicrmw_uincwrap`.
  case atomicReadModifyWrite(ReadModifyWriteOperation, AtomicOrdering, MachineType.ID)

  /// In LLVM: `cmpxchg`.
  case compareExchange(weak: Bool, AtomicOrdering, AtomicOrdering, MachineType.ID)

  case store(AtomicOrdering?, MachineType.ID)

  case load(AtomicOrdering?, MachineType.ID)

  case fence(singleThread: Bool, AtomicOrdering)

}

extension BuiltinFunction {

  /// Returns the type of the function, using `s` to create unique type identities.
  public func type(uniquingTypesWith s: inout TypeStore) -> AnyTypeIdentity {
    let word = s.demand(MachineType.word)
    let ptr = s.demand(MachineType.ptr)
    let i1 = s.demand(MachineType.i(1))

    switch self {
    case .trap:
      return s.demand(Arrow(to: .never)).erased

    case .addressOf:
      let t0 = s.demand(GenericParameter.nth(0, .proper))
      let t1 = Arrow(
        inputs: [.init(label: "of", access: .let, type: t0.erased)], output: ptr.erased)
      let t2 = s.demand(t1).erased
      let t3 = s.demand(UniversalType(parameters: [t0], head: t2))
      return t3.erased

    case .assumeInitialized:
      let t0 = s.demand(GenericParameter.nth(0, .proper))
      let t1 = Arrow(inputs: [.init(label: nil, access: .auto, type: t0.erased)], output: .void)
      let t2 = s.demand(t1).erased
      let t3 = s.demand(UniversalType(parameters: [t0], head: t2))
      return t3.erased

    case .alloca:
      return s.demand(Arrow(word, to: ptr)).erased
    case .add(_, let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .sub(_, let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .mul(_, let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .udiv(_, let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .sdiv(_, let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .urem(let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .srem(let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .shl(let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .ashr(let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .lshr(let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .and(let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .or(let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .xor(let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .signedAdditionWithOverflow(let t):
      let u = s.demand(Tuple([t.erased, i1.erased])).erased
      return s.demand(Arrow(t, t, to: u)).erased
    case .unsignedAdditionWithOverflow(let t):
      let u = s.demand(Tuple([t.erased, i1.erased])).erased
      return s.demand(Arrow(t, t, to: u)).erased
    case .signedSubtractionWithOverflow(let t):
      let u = s.demand(Tuple([t.erased, i1.erased])).erased
      return s.demand(Arrow(t, t, to: u)).erased
    case .unsignedSubtractionWithOverflow(let t):
      let u = s.demand(Tuple([t.erased, i1.erased])).erased
      return s.demand(Arrow(t, t, to: u)).erased
    case .signedMultiplicationWithOverflow(let t):
      let u = s.demand(Tuple([t.erased, i1.erased])).erased
      return s.demand(Arrow(t, t, to: u)).erased
    case .unsignedMultiplicationWithOverflow(let t):
      let u = s.demand(Tuple([t.erased, i1.erased])).erased
      return s.demand(Arrow(t, t, to: u)).erased
    case .icmp(_, let t):
      return s.demand(Arrow(t, t, to: i1)).erased
    case .trunc(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .truncateOrSignExtend(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .truncateOrZeroExtend(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .zext(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .sext(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .uitofp(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .sitofp(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .inttoptr:
      return s.demand(Arrow(word, to: ptr)).erased
    case .ptrtoint:
      return s.demand(Arrow(ptr, to: word)).erased
    case .fadd(_, let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .fsub(_, let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .fmul(_, let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .fdiv(_, let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .frem(_, let t):
      return s.demand(Arrow(t, t, to: t)).erased
    case .fcmp(_, _, let t):
      return s.demand(Arrow(t, t, to: i1)).erased
    case .fptrunc(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .fpext(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .fptoui(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .fptosi(let f, let d):
      return s.demand(Arrow(f, to: d)).erased
    case .ctpop(let t):
      return s.demand(Arrow(t, to: t)).erased
    case .ctlz(let t):
      return s.demand(Arrow(t, to: t)).erased
    case .cttz(let t):
      return s.demand(Arrow(t, to: t)).erased
    case .zeroinitializer(let t):
      return s.demand(Arrow(inputs: [], output: t.erased)).erased
    case .advancedByBytes(let byteOffset, _):
      return s.demand(Arrow(ptr, byteOffset, to: ptr)).erased
    case .atomicReadModifyWrite(_, _, let t):
      return s.demand(Arrow(ptr, t, to: t)).erased
    case .compareExchange(_, _, _, let t):
      let u = s.demand(Tuple([t.erased, i1.erased])).erased
      return s.demand(Arrow(ptr, t, t, to: u)).erased
    case .store(_, let t):
      return s.demand(Arrow(ptr, t, to: AnyTypeIdentity.void)).erased
    case .load(_, let t):
      return s.demand(Arrow(ptr, to: t)).erased
    case .fence:
      return s.demand(Arrow(to: .void)).erased
    }
  }

}

extension BuiltinFunction: Showable {

  /// Returns the part of the name of this function that comes before the parentheses.
  public func show(using printer: inout TreePrinter) -> String {
    switch self {
    case .trap:
      return "trap"
    case .addressOf:
      return "address"
    case .assumeInitialized(let b):
      return "assume_\(b ? "" : "un")initialized"
    case .alloca(let t):
      return printer.format("alloca_%T", [t.erased])
    case .add(let p, let t) where p == .ignore:
      return printer.format("add_%T", [t.erased])
    case .add(let p, let t):
      return printer.format("add_\(p)_%T", [t.erased])
    case .sub(let p, let t) where p == .ignore:
      return printer.format("sub_%T", [t.erased])
    case .sub(let p, let t):
      return printer.format("sub_\(p)_%T", [t.erased])
    case .mul(let p, let t) where p == .ignore:
      return printer.format("mul_%T", [t.erased])
    case .mul(let p, let t):
      return printer.format("mul_\(p)_%T", [t.erased])
    case .udiv(let e, let t):
      return printer.format(e ? "udiv_exact_%T" : "udiv_%T", [t.erased])
    case .sdiv(let e, let t):
      return printer.format(e ? "sdiv_exact_%T" : "sdiv_%T", [t.erased])
    case .urem(let t):
      return printer.format("urem_%T", [t.erased])
    case .srem(let t):
      return printer.format("srem_%T", [t.erased])
    case .shl(let t):
      return printer.format("shl_%T", [t.erased])
    case .ashr(let t):
      return printer.format("ashr_%T", [t.erased])
    case .lshr(let t):
      return printer.format("lshr_%T", [t.erased])
    case .and(let t):
      return printer.format("and_%T", [t.erased])
    case .or(let t):
      return printer.format("or_%T", [t.erased])
    case .xor(let t):
      return printer.format("xor_%T", [t.erased])
    case .signedAdditionWithOverflow(let t):
      return printer.format("sadd_with_overflow_%T", [t.erased])
    case .unsignedAdditionWithOverflow(let t):
      return printer.format("uadd_with_overflow_%T", [t.erased])
    case .signedSubtractionWithOverflow(let t):
      return printer.format("ssub_with_overflow_%T", [t.erased])
    case .unsignedSubtractionWithOverflow(let t):
      return printer.format("usub_with_overflow_%T", [t.erased])
    case .signedMultiplicationWithOverflow(let t):
      return printer.format("smul_with_overflow_%T", [t.erased])
    case .unsignedMultiplicationWithOverflow(let t):
      return printer.format("umul_with_overflow_%T", [t.erased])
    case .icmp(let p, let t):
      return printer.format("icmp_\(p)_%T", [t.erased])
    case .trunc(let l, let r):
      return printer.format("trunc_%T_%T", [l.erased, r.erased])
    case .truncateOrZeroExtend(let l, let r):
      return printer.format("trunc_or_zext_%T_%T", [l.erased, r.erased])
    case .truncateOrSignExtend(let l, let r):
      return printer.format("trunc_or_sext_%T_%T", [l.erased, r.erased])
    case .zext(let l, let r):
      return printer.format("zext_%T_%T", [l.erased, r.erased])
    case .sext(let l, let r):
      return printer.format("sext_%T_%T", [l.erased, r.erased])
    case .uitofp(let l, let r):
      return printer.format("uitofp_%T_%T", [l.erased, r.erased])
    case .sitofp(let l, let r):
      return printer.format("sitofp_%T_%T", [l.erased, r.erased])
    case .inttoptr:
      return "inttoptr"
    case .ptrtoint:
      return "ptrtoint"
    case .fadd(let f, let t) where f.isEmpty:
      return printer.format("fadd_%T", [t.erased])
    case .fadd(let f, let t):
      return printer.format("fadd_\(f)_%T", [t.erased])
    case .fsub(let f, let t) where f.isEmpty:
      return printer.format("fsub_%T", [t.erased])
    case .fsub(let f, let t):
      return printer.format("fsub_\(f)_%T", [t.erased])
    case .fmul(let f, let t) where f.isEmpty:
      return printer.format("fmul_%T", [t.erased])
    case .fmul(let f, let t):
      return printer.format("fmul_\(f)_%T", [t.erased])
    case .fdiv(let f, let t) where f.isEmpty:
      return printer.format("fdiv_%T", [t.erased])
    case .fdiv(let f, let t):
      return printer.format("fdiv_\(f)_%T", [t.erased])
    case .frem(let f, let t) where f.isEmpty:
      return printer.format("frem_%T", [t.erased])
    case .frem(let f, let t):
      return printer.format("frem_\(f)_%T", [t.erased])
    case .fcmp(let f, let p, let t) where f.isEmpty:
      return printer.format("fcmp_\(p)_%T", [t.erased])
    case .fcmp(let f, let p, let t):
      return printer.format("fcmp_\(f)_\(p)_%T", [t.erased])
    case .fptrunc(let l, let r):
      return printer.format("fptrunc_%T_%T", [l.erased, r.erased])
    case .fpext(let l, let r):
      return printer.format("fpext_%T_%T", [l.erased, r.erased])
    case .fptoui(let l, let r):
      return printer.format("fptoui_%T_%T", [l.erased, r.erased])
    case .fptosi(let l, let r):
      return printer.format("fptosi_%T_%T", [l.erased, r.erased])
    case .ctpop(let t):
      return printer.format("ctpop_%T", [t.erased])
    case .ctlz(let t):
      return printer.format("ctlz_%T", [t.erased])
    case .cttz(let t):
      return printer.format("cttz_%T", [t.erased])
    case .zeroinitializer(let t):
      return printer.format("zeroinitializer_%T", [t.erased])
    case .advancedByBytes(let t, let inBounds):
      return printer.format("advanced_by_bytes_\(inBounds ? "inbounds_" : "")%T", [t.erased])
    case .atomicReadModifyWrite(let f, let o, let t):
      return printer.format("atomicrmw_\(f)_\(o)_%T", [t.erased])
    case .compareExchange(let w, let s, let f, let t):
      return printer.format("cmpxchg\(w ? "weak" : "")_\(s)_\(f)_%T", [t.erased])
    case .store(.some(let o), let t):
      return printer.format("store_atomic_\(o)_%T", [t.erased])
    case .store(_, let t):
      return printer.format("store_%T", [t.erased])
    case .load(.some(let o), let t):
      return printer.format("load_atomic_\(o)_%T", [t.erased])
    case .load(_, let t):
      return printer.format("load_%T", [t.erased])
    case .fence(singleThread: true, let o):
      return "fence_singlethread_\(o)"
    case .fence(_, let o):
      return "fence_\(o)"
    }
  }

}

// MARK: Parsing

extension BuiltinFunction {

  /// An instance whose name—up to the open parenthesis—is `n`, or `nil` if no such
  /// built-in function exists.
  public init?(_ n: String, uniquingTypesWith s: inout TypeStore) {
    var tokens = n.split(separator: "_")[...]

    // The first token is the LLVM instruction name.
    guard let head = tokens.popFirst() else { return nil }
    switch head {
    case "trap":
      self = .trap
    case "address":
      if !tokens.isEmpty { return nil }
      self = .addressOf
    case "advanced":
      guard let ((_, b), t) = advancedByBytesTail(&tokens) else { return nil }
      self = .advancedByBytes(byteOffset: s.demand(t), inBounds: b != nil)
    case "assume" where tokens.first == "initialized":
      self = .assumeInitialized(true)
    case "assume" where tokens.first == "uninitialized":
      self = .assumeInitialized(false)
    case "alloca":
      guard let t = machineType(&tokens) else { return nil }
      self = .alloca(s.demand(t))
    case "add":
      guard let (p, t) = integerArithmeticTail(&tokens) else { return nil }
      self = .add(p, s.demand(t))
    case "sub":
      guard let (p, t) = integerArithmeticTail(&tokens) else { return nil }
      self = .sub(p, s.demand(t))
    case "mul":
      guard let (p, t) = integerArithmeticTail(&tokens) else { return nil }
      self = .mul(p, s.demand(t))
    case "udiv":
      guard let (p, t) = (maybe("exact") + machineType)(&tokens) else { return nil }
      self = .udiv(exact: p != nil, s.demand(t))
    case "sdiv":
      guard let (p, t) = (maybe("exact") + machineType)(&tokens) else { return nil }
      self = .sdiv(exact: p != nil, s.demand(t))
    case "urem":
      guard let t = machineType(&tokens) else { return nil }
      self = .urem(s.demand(t))
    case "srem":
      guard let t = machineType(&tokens) else { return nil }
      self = .srem(s.demand(t))

    case "shl":
      guard let t = machineType(&tokens) else { return nil }
      self = .shl(s.demand(t))
    case "ashr":
      guard let t = machineType(&tokens) else { return nil }
      self = .ashr(s.demand(t))
    case "lshr":
      guard let t = machineType(&tokens) else { return nil }
      self = .lshr(s.demand(t))
    case "and":
      guard let t = machineType(&tokens) else { return nil }
      self = .and(s.demand(t))
    case "or":
      guard let t = machineType(&tokens) else { return nil }
      self = .or(s.demand(t))
    case "xor":
      guard let t = machineType(&tokens) else { return nil }
      self = .xor(s.demand(t))

    case "sadd":
      guard let t = integerArithmeticWithOverflowTail(&tokens) else { return nil }
      self = .signedAdditionWithOverflow(s.demand(t))
    case "uadd":
      guard let t = integerArithmeticWithOverflowTail(&tokens) else { return nil }
      self = .unsignedAdditionWithOverflow(s.demand(t))
    case "ssub":
      guard let t = integerArithmeticWithOverflowTail(&tokens) else { return nil }
      self = .signedSubtractionWithOverflow(s.demand(t))
    case "usub":
      guard let t = integerArithmeticWithOverflowTail(&tokens) else { return nil }
      self = .unsignedSubtractionWithOverflow(s.demand(t))
    case "smul":
      guard let t = integerArithmeticWithOverflowTail(&tokens) else { return nil }
      self = .signedMultiplicationWithOverflow(s.demand(t))
    case "umul":
      guard let t = integerArithmeticWithOverflowTail(&tokens) else { return nil }
      self = .unsignedMultiplicationWithOverflow(s.demand(t))
    case "icmp":
      guard let (p, t) = integerComparisonTail(&tokens) else { return nil }
      self = .icmp(p, s.demand(t))

    case "trunc":
      guard let (o, f, d) = integerTruncationTail(&tokens) else { return nil }
      switch o {
      case .truncate:
        self = .trunc(s.demand(f), s.demand(d))
      case .truncateOrZeroExtend:
        self = .truncateOrZeroExtend(s.demand(f), s.demand(d))
      case .truncateOrSignExtend:
        self = .truncateOrSignExtend(s.demand(f), s.demand(d))
      }

    case "zext":
      guard let (f, d) = (machineType + machineType)(&tokens) else { return nil }
      self = .zext(s.demand(f), s.demand(d))

    case "sext":
      guard let (f, d) = (machineType + machineType)(&tokens) else { return nil }
      self = .sext(s.demand(f), s.demand(d))

    case "uitofp":
      guard let (f, d) = (machineType + machineType)(&tokens) else { return nil }
      self = .uitofp(s.demand(f), s.demand(d))

    case "sitofp":
      guard let (f, d) = (machineType + machineType)(&tokens) else { return nil }
      self = .sitofp(s.demand(f), s.demand(d))

    case "inttoptr":
      self = .inttoptr

    case "ptrtoint":
      self = .ptrtoint

    case "fadd":
      guard let (p, t) = floatingPointArithmeticTail(&tokens) else { return nil }
      self = .fadd(p, s.demand(t))

    case "fsub":
      guard let (p, t) = floatingPointArithmeticTail(&tokens) else { return nil }
      self = .fsub(p, s.demand(t))

    case "fmul":
      guard let (p, t) = floatingPointArithmeticTail(&tokens) else { return nil }
      self = .fmul(p, s.demand(t))

    case "fdiv":
      guard let (p, t) = floatingPointArithmeticTail(&tokens) else { return nil }
      self = .fdiv(p, s.demand(t))

    case "frem":
      guard let (p, t) = floatingPointArithmeticTail(&tokens) else { return nil }
      self = .frem(p, s.demand(t))

    case "fcmp":
      guard let (p, t) = floatingPointComparisonTail(&tokens) else { return nil }
      self = .fcmp(p.0, p.1, s.demand(t))

    case "fptrunc":
      guard let (f, d) = (machineType + machineType)(&tokens) else { return nil }
      self = .fptrunc(s.demand(f), s.demand(d))

    case "fpext":
      guard let (f, d) = (machineType + machineType)(&tokens) else { return nil }
      self = .fpext(s.demand(f), s.demand(d))

    case "fptoui":
      guard let (f, d) = (machineType + machineType)(&tokens) else { return nil }
      self = .fptoui(s.demand(f), s.demand(d))

    case "fptosi":
      guard let (f, d) = (machineType + machineType)(&tokens) else { return nil }
      self = .fptosi(s.demand(f), s.demand(d))

    case "ctpop":
      guard let t = machineType(&tokens) else { return nil }
      self = .ctpop(s.demand(t))

    case "ctlz":
      guard let t = machineType(&tokens) else { return nil }
      self = .ctlz(s.demand(t))

    case "cttz":
      guard let t = machineType(&tokens) else { return nil }
      self = .cttz(s.demand(t))

    case "zeroinitializer":
      guard let t = machineType(&tokens) else { return nil }
      self = .zeroinitializer(s.demand(t))

    case "cmpxchg":
      guard let ((o, y), t) = atomicUpdateTail(&tokens), y.isLoad else { return nil }
      self = .compareExchange(weak: false, o, y, s.demand(t))

    case "cmpxchgweak":
      guard let ((o, y), t) = atomicUpdateTail(&tokens), y.isLoad else { return nil }
      self = .compareExchange(weak: true, o, y, s.demand(t))

    case "atomicrmw":
      guard let ((f, o), t) = atomicReadModifyWriteOperationTail(&tokens) else { return nil }
      self = .atomicReadModifyWrite(f, o, s.demand(t))

    case "store":
      guard let (o, t) = storeOrLoadTail(&tokens, ordering: \.isStore) else { return nil }
      self = .store(o, s.demand(t))

    case "load":
      guard let (o, t) = storeOrLoadTail(&tokens, ordering: \.isLoad) else { return nil }
      self = .load(o, s.demand(t))

    case "fence":
      guard let (s, o) = (maybe("singlethread") + atomicOrdering)(&tokens), o.isFence else {
        return nil
      }
      self = .fence(singleThread: s != nil, o)

    default:
      return nil
    }
  }

}

/// The semantics of an integer conversion.
private enum IntegerConversion {

  /// Truncation.
  case truncate

  /// Truncation or zero-extension.
  case truncateOrZeroExtend

  /// Truncation of sign-extension.
  case truncateOrSignExtend

}

/// A function that parses an instance of `T` by consuming a prefix of tokens from `stream`, or
/// returns `nil` if such instance cannot be parsed.
///
/// - Note: a prefix of `tokens` may have been consumed even if the function returns `nil`.
private typealias BuiltinFunctionParser<T> =
  @Sendable (_ stream: inout ArraySlice<Substring>) -> T?

/// Returns a parser that consumes an element equal to `s` and returns `.some(s)`, or returns
/// `.some(nil)` if such an element can't be consumed.
private func maybe(_ s: String) -> BuiltinFunctionParser<String?> {
  { (stream: inout ArraySlice<Substring>) -> String?? in
    if let r = exactly(s)(&stream) { return .some(r) }
    return .some(nil)
  }
}

/// Returns a parser that consumes and returns an element equal to `s`.
private func exactly(_ s: String) -> BuiltinFunctionParser<String> {
  { (stream: inout ArraySlice<Substring>) -> String? in
    stream.first == s[...] ? (stream.popFirst(), .some(s)).1 : nil
  }
}

/// Returns a parser that returns the result of applying `a` and then `b` or `nil` if either `a`
/// or `b` returns `nil`.
private func + <A, B>(
  _ a: @escaping BuiltinFunctionParser<A>, _ b: @escaping BuiltinFunctionParser<B>
) -> BuiltinFunctionParser<(A, B)> {
  { (stream: inout ArraySlice<Substring>) -> (A, B)? in
    a(&stream).flatMap({ (x) in b(&stream).map({ (y) in (x, y) }) })
  }
}

/// Returns a parser that returns an instance of `T` if it can be built by consuming the next
/// element in the stream.
private func take<T: RawRepresentable & SendableMetatype>(
  _: T.Type
) -> BuiltinFunctionParser<T> where T.RawValue == String {
  { (stream: inout ArraySlice<Substring>) -> T? in
    stream.popFirst().flatMap({ (x) in T(rawValue: .init(x)) })
  }
}

/// Returns a built-in type parsed from `stream`.
private func machineType(_ stream: inout ArraySlice<Substring>) -> MachineType? {
  stream.popFirst().flatMap(MachineType.init(_:))
}

/// Returns the longest sequence of floating-point math flags that can be parsed from `stream`.
private func mathFlags(_ stream: inout ArraySlice<Substring>) -> MathFlags {
  var result: MathFlags = []
  while let x = stream.first {
    guard let y = MathFlags(x) else { break }
    stream.removeFirst()
    result.insert(y)
  }
  return result
}

/// Returns an overflow behavior parsed from `stream` or `.ignore` if none can be parsed.
private func overflowBehavior(_ stream: inout ArraySlice<Substring>) -> OverflowBehavior {
  switch stream.first {
  case "nuw":
    stream.removeFirst()
    return .nuw
  case "nsw":
    stream.removeFirst()
    return .nsw
  default:
    return .ignore
  }
}

/// Parses the parameters and type of an integer arithmetic instruction with overflow reporting.
private func integerArithmeticWithOverflowTail(
  _ stream: inout ArraySlice<Substring>
) -> MachineType? {
  let p = exactly("with") + exactly("overflow") + machineType
  return p(&stream).map(\.1)
}

/// Parses the parameters and type of an integer truncation instruction.
private func integerTruncationTail(
  _ stream: inout ArraySlice<Substring>
) -> (IntegerConversion, MachineType, MachineType)? {
  var conversion = IntegerConversion.truncate
  if stream.first == "or" {
    stream.removeFirst()
    switch stream.popFirst() {
    case "zext":
      conversion = .truncateOrZeroExtend
    case "sext":
      conversion = .truncateOrSignExtend
    default:
      return nil
    }
  }

  let tail = machineType + machineType
  return tail(&stream).map({ (t, u) in (conversion, t, u) })
}

/// Parses type of and atomic ordering (if defined) of a store or load.
private func storeOrLoadTail(
  _ stream: inout ArraySlice<Substring>, ordering isValidOrdering: (AtomicOrdering) -> Bool
) -> (AtomicOrdering?, MachineType)? {
  if stream.first == "atomic" {
    stream.removeFirst()
    return (atomicOrdering + machineType)(&stream).flatMap { (o, t) in
      isValidOrdering(o) ? (.some(o), t) : nil
    }
  } else {
    return machineType(&stream).map({ (t) in (nil, t) })
  }
}

/// Parses the parameters and type of `advanced_by_bytes`.
private let advancedByBytesTail =
  exactly("by") + exactly("bytes") + maybe("inbounds") + machineType

/// Parses the parameters and type of an integer arithmetic instruction.
private let integerArithmeticTail =
  overflowBehavior + machineType

/// Parses the parameters and type of `icmp`.
private let integerComparisonTail =
  take(IntegerPredicate.self) + machineType

/// Parses the parameters and type of a floating-point arithmetic instruction.
private let floatingPointArithmeticTail =
  mathFlags + machineType

/// Parses the parameters and type of `fcmp`.
private let floatingPointComparisonTail =
  mathFlags + take(FloatingPointPredicate.self) + machineType

/// Parses the ordering of an atomic operation.
private let atomicOrdering =
  take(AtomicOrdering.self)

/// Parses the ordering and type of an atomic update.
private let atomicUpdateTail =
  atomicOrdering + atomicOrdering + machineType

/// Parses the name, ordering and type of an atomic read-modify-write operation.
private let atomicReadModifyWriteOperationTail =
  take(ReadModifyWriteOperation.self) + atomicOrdering + machineType
