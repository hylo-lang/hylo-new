import OrderedCollections

/// The context for mangling a symbol.
///
/// It maintains the state of the mangling process, including the output being built, as well as
/// the lookup tables and current qualification.
internal struct ManglingContext {

  // Functions named `addIf` return `true` if the condition is met; otherwise, they return `false`
  // without modifying `self`.

  /// The mangled string being built.
  internal private(set) var output: String

  /// A table mapping mangled strings to their position in the string lookup table.
  private var stringPosition: [String: Int] = [:]

  /// A table mapping mangled symbols to their position in the symbol lookup table.
  private var symbolPosition: [MangledSymbol: Int] = [:]

  /// The number of entries in the symbol lookup table of the demangler.
  ///
  /// The demangler adds an entry to its table each time it reads a symbol that is not a lookup,
  /// even if it has already read that symbol. Hence, this number may be greater than the number of
  /// symbols in `symbolPosition`.
  private var symbolCount = 0

  /// The innermost scope being mangled, if any.
  private var qualification: ScopeIdentity?

  /// A table mapping known symbols to their reserved mangled identifier.
  private var reserved: [MangledSymbol: ReservedSymbol] = [:]

  /// The number of declaration chains that ended with the last symbol added to `output`.
  ///
  /// A `declarationEnd` operator is written for each of these chains before the next symbol unless
  /// that symbol is known not to read as the continuation of a declaration chain, i.e., unless it
  /// is an operator that ends declaration chains or an integer less than 10.
  private var declarationChainsToDisambiguate: UInt8 = 0

  /// Creates an instance for mangling symbols in `program`.
  internal init(_ program: Program) {
    output = ""
    initializeReservedSymbols(program: program)
  }

  /// Initializes the table of reserved symbols.
  private mutating func initializeReservedSymbols(program: Program) {
    reserved[.type(.never)] = .never
    reserved[.type(.void)] = .void
    if program.containsStandardLibrary {
      let stdlib = program.modules.values.first(where: { (m) in m.isStandardLibrary })!
      reserved[.module(stdlib.identity)] = .hylo
      registerStandardLibraryDeclaration(.bool, as: .bool, in: program)
      registerStandardLibraryDeclaration(.int, as: .int, in: program)
      registerStandardLibraryDeclaration(.int64, as: .int64, in: program)
    }
  }

  /// Extends `self.reserved` to associate the declaration of `d` to the reserved symbol `s`.
  private mutating func registerStandardLibraryDeclaration(
    _ d: Program.StandardLibraryEntity, as s: ReservedSymbol, in program: Program
  ) {
    reserved[.node(AnySyntaxIdentity(program.standardLibraryDeclaration(d)))] = s
  }

  /// Writes `x` to `self.output`.
  @inline(__always)
  private mutating func add<T: TextOutputStreamable>(_ x: T) {
    ensureDeclarationEndDisambiguation()
    x.write(to: &output)
  }

  /// Writes a `declarationEnd` operator for each declaration chain that ended with the last symbol
  /// added to `output` and resets `declarationChainsToDisambiguate` to `0`.
  @inline(__always)
  private mutating func ensureDeclarationEndDisambiguation() {
    let e = exchange(&declarationChainsToDisambiguate, with: 0)
    for _ in 0..<e {
      add(operator: .declarationEnd)
    }
  }

  /// Writes `string` to `output`, prefixed by its length encoded as a variable-length integer.
  internal mutating func add<T: StringProtocol>(string: T) {
    ensureDeclarationEndDisambiguation()
    let s = String(string)

    if s.isEmpty {
      add(integer: 0)
    } else if let n = stringPosition[s] {
      add(integer: 1)
      add(integer: n)
    } else {
      add(integer: s.count + 2)
      add(string)
      stringPosition[s] = stringPosition.count
    }
  }

  /// Prepares `output` for writing `v` encoded as a variable-length integer.
  ///
  /// Integers less than 10 are encoded with a decimal digit, which can't start an operator.
  private mutating func ensureIntegerDisambiguation<T: BinaryInteger>(for v: T) {
    if v >= 10 {
      ensureDeclarationEndDisambiguation()
    }
    declarationChainsToDisambiguate = 0
  }

  /// Writes non-negative `v` encoded as a variable-length integer to `output`.
  internal mutating func add(integer v: Int) {
    ensureIntegerDisambiguation(for: v)
    Base64VarUInt(UInt(bitPattern: v)).write(to: &output)
  }

  /// Writes `v` encoded as a variable-length integer to `output`.
  internal mutating func add(integer v: UInt32) {
    ensureIntegerDisambiguation(for: v)
    Base64VarUInt(UInt64(v)).write(to: &output)
  }

  /// Writes `v` encoded as a variable-length integer to `output`.
  internal mutating func add(integer v: UInt64) {
    ensureIntegerDisambiguation(for: v)
    Base64VarUInt(v).write(to: &output)
  }

  /// Writes the raw value of `v` encoded as a base 64 digit to `output`.
  internal mutating func add<T: RawRepresentable<UInt8>>(base64Digit v: T) {
    add(base64Digit: v.rawValue)
  }

  /// Writes `v` encoded as a base 64 digit to `output`.
  internal mutating func add(base64Digit v: UInt8) {
    ensureDeclarationEndDisambiguation()
    add(Base64Digit(rawValue: v)!.description)
  }

  /// Writes `o` to `output`.
  internal mutating func add(operator o: ManglingOperator) {
    if declarationChainsToDisambiguate != 0 && !o.endsDeclarationChain {
      ensureDeclarationEndDisambiguation()
    }
    declarationChainsToDisambiguate = 0
    o.write(to: &output)
  }

  /// Writes the mangled representation of `items` to `output`, calling `addItem` to mangle each
  /// individual element.
  internal mutating func add<T: Collection>(
    items: T,
    appendingEachWith addItem: (inout Self, T.Element) -> Void
  ) {
    add(integer: items.count)
    for i in items {
      addItem(&self, i)
    }
  }

  /// Marks the end of a declaration.
  internal mutating func endDeclaration() {
    declarationChainsToDisambiguate += 1
  }

  /// Records that `s` has just been written in full (i.e., not as a lookup), associating it with
  /// its position in the symbol lookup table if it is not reserved.
  ///
  /// A symbol may be written in full more than once. That happens when it is recorded while its
  /// own qualification is being written (e.g., a generic parameter occurring in the type of the
  /// function that declares it). Each occurrence takes a position in the table of the demangler,
  /// but only the last one is complete: the others are nested in the qualification of the symbol
  /// and refer to it with relative lookups, which can't be resolved outside of that qualification.
  /// Hence, `s` is associated with the position of its last occurrence.
  internal mutating func record(symbol s: MangledSymbol) {
    defer { symbolCount += 1 }
    if reserved.keys.contains(s) { return }
    symbolPosition[s] = symbolCount
  }

  /// Records `q` as the innermost scope being mangled, and returns the previous recorded value.
  internal mutating func record(qualification q: ScopeIdentity?) -> ScopeIdentity? {
    exchange(&qualification, with: q)
  }

  /// Writes a lookup reference to `s` iff `s` is reserved or has already been inserted in the
  /// symbol lookup table.
  internal mutating func addIf(reservedOrRecorded s: MangledSymbol) -> Bool {
    addIf(reserved: s) || addIf(recorded: s)
  }

  /// Writes a lookup reference to `s` iff `s` is a reserved mangling symbol.
  private mutating func addIf(reserved s: MangledSymbol) -> Bool {
    if let r = reserved[s] {
      if case .type = s {
        add(operator: .reservedType)
      } else {
        add(operator: .reserved)
      }
      r.write(to: &output)
      return true
    } else {
      return false
    }
  }

  /// Writes a lookup reference to `s` iff `s` is in the lookup table.
  private mutating func addIf(recorded s: MangledSymbol) -> Bool {
    if let p = symbolPosition[s] {
      if case .type = s {
        add(operator: .lookupType)
      } else {
        add(operator: .lookup)
      }
      add(integer: p)
      return true
    } else {
      return false
    }
  }

  /// If `q` is the qualification accumulated so far, writes a lookup reference to it.
  internal mutating func addIf(qualification q: ScopeIdentity) -> Bool {
    if q == qualification {
      add(operator: .lookupRelative)
      return true
    } else {
      return false
    }
  }

  /// If `q` is known, meaning we can trivially reference it without emitting more qualifications
  /// manually, writes a lookup reference to it.
  ///
  /// `q` is considered known iff it's reserved, has already been inserted in the symbol lookup
  /// table, or is the innermost scope being mangled.
  internal mutating func addIf(referenceable q: ScopeIdentity) -> Bool {
    addIf(reservedOrRecorded: q.asSymbol) || addIf(qualification: q)
  }

}
