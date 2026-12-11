import FoundationShim
import Utilities

/// Hylo's mangling algorithm.
internal struct ManglingEncoding: Sendable {

  // Mangling conventions:
  //
  // We mangle three sorts of symbols:
  // - entities (declarations, translation units, modules, scopes)
  // - types
  // - witness tables (`IRWitnessTable`)
  //
  // For entities, we encode the full qualification first, from outermost to innermost.
  //
  // We memoize encoded entities. If we first encode `M0.TU.A.B.C` and later need `M0.TU.A.D`,
  // we emit a lookup token for the shared `M0.TU.A` prefix. While encoding entities that are not
  // finished yet, we can emit a relative-lookup token to refer to the innermost open entity.
  // In the example above, generic parameters can refer to `M0.TU.A.D` while `M0.TU.A.D` is still
  // being encoded.
  //
  // We also memoize strings. Repeated strings are encoded with a string-lookup token.
  // Some common symbols are reserved and encoded with dedicated reserved tokens.
  //
  // Declaration chains:
  //
  // The encoding of a qualified entity is called a declaration chain. It is a sequence of links,
  // each introduced by an entity operator, going from the outermost qualification of the entity
  // to the entity itself. For example, `M0.TU.A.B` is encoded as a chain of four links. A link is
  // either the encoding of a single entity sans qualification or a token (i.e., a lookup, a
  // relative lookup, or a reserved symbol) standing for a part of the chain that does not have to
  // be spelled out.
  //
  // A chain has no length prefix. Instead, the demangler reads links for as long as the next
  // token is an entity operator that can continue a chain. Hence, a chain ends at the end of the
  // input, before an operator that can't continue a chain (see `endsDeclarationChain`), i.e., a
  // non-entity operator or an operator that can only start a new chain (a module, a reserved
  // symbol, or a relative lookup), or before anything that does not read as an operator. The
  // mangler relies on the latter only for decimal digits, which can never start an operator.
  //
  // That rule is ambiguous when a chain is followed by something that reads as an operator
  // continuing it, like another chain starting with a lookup, or a string or integer whose
  // encoding starts with the spelling of an entity operator. In those cases we write a
  // `declarationEnd` token after the chain, which the demangler consumes to stop reading links.
  // The same goes for data whose encoding starts with the spelling of `declarationEnd` itself.
  //
  // `ManglingContext` keeps track of the chains that have just ended and decides whether to write
  // the token from what comes next, conservatively:
  // - before an operator, iff that operator can continue a chain;
  // - before an integer, unless it is less than 10 and thus encoded as a decimal digit;
  // - before a string or a base 64 digit, always.
  // Hence, the token may be present even if the chain would be read correctly without it.
  //
  // Chains nest. For example, the name of an existentialized function is a link that wraps the
  // chain encoding the name of another function, and can itself be followed by more data. Hence,
  // several chains may end at the same position. Since reading each of them consumes exactly one
  // `declarationEnd` token, we write one token for each of the chains ending at that position.

  /// The program defining the symbols being mangled.
  private let program: Program

  /// Creates an instance mangling symbols defined in `program`.
  internal init(_ program: Program) {
    self.program = program
  }

  /// Writes to `output` the mangled representation of `s`.
  internal mutating func mangled(type s: AnyTypeIdentity, to output: inout ManglingContext) {
    append(type: s, to: &output)
  }

  /// Writes to `output` the mangled representation of `s`.
  internal mutating func mangled(decl s: DeclarationIdentity, to output: inout ManglingContext) {
    append(decl: s, to: &output)
  }

  /// Writes to `output` the mangled representation of `n`.
  internal mutating func mangled(function n: IRFunction.Name, to output: inout ManglingContext) {
    append(function: n, to: &output)
  }

  /// Writes to `output` the mangled representation of `n`.
  internal mutating func mangled(global n: IRGlobal.Name, to output: inout ManglingContext) {
    append(global: n, to: &output)
  }

  /// Writes to `output` the mangled representation of `s`.
  internal mutating func mangled(table s: IRWitnessTable, to output: inout ManglingContext) {
    append(table: s, to: &output)
  }

  /// Returns the demangled symbol from `source`.
  ///
  /// An error is returned if `source` is not fully consumed when this function returns.
  internal static func demangle(from source: inout DemanglingContext) -> DemangledSymbol {
    guard let o = source.peekOperator() else { return .error(nil, remaining: source.remaining) }
    let r: DemangledSymbol
    if o.isEntityOperator {
      r = .entity(takeEntity(from: &source))
    } else if o.isTypeOperator {
      r = .type(takeType(from: &source))
    } else {
      if source.takeOperator() == .witnessTable {
        r = takeWitnessTable(from: &source)
      } else {
        return .error(nil, remaining: source.remaining)
      }
    }
    return source.isComplete ? r : .error(r, remaining: source.remaining)
  }

  /// Writes the mangled representation of `d` to `output`.
  private mutating func append(decl d: DeclarationIdentity, to output: inout ManglingContext) {
    if output.addIf(reservedOrRecorded: .node(.init(d))) {
      output.endDeclaration()
      return
    }

    // First add the qualification of the declaration.
    appendQualification(of: d, to: &output)
    // If this is a scope, then just add it as a scope and finish.
    if let s = program.castToScope(d) {
      append(scope: s, to: &output)
      output.endDeclaration()
      return
    }

    // Handle declarations that are not scopes.
    switch program.tag(of: d) {
    case AssociatedTypeDeclaration.self:
      append(unqualified: AssociatedTypeDeclaration.ID(uncheckedFrom: d.erased), to: &output)
    case BindingDeclaration.self:
      append(unqualified: BindingDeclaration.ID(uncheckedFrom: d.erased), to: &output)
    case EnumCaseDeclaration.self:
      append(unqualified: EnumCaseDeclaration.ID(uncheckedFrom: d.erased), to: &output)
    case ImportDeclaration.self:
      append(unqualified: ImportDeclaration.ID(uncheckedFrom: d.erased), to: &output)
    case GenericParameterDeclaration.self:
      append(unqualified: GenericParameterDeclaration.ID(uncheckedFrom: d.erased), to: &output)
    case ParameterDeclaration.self:
      append(unqualified: ParameterDeclaration.ID(uncheckedFrom: d.erased), to: &output)
    case VariableDeclaration.self:
      append(unqualified: VariableDeclaration.ID(uncheckedFrom: d.erased), to: &output)
    default:
      program.unexpected(d)
    }

    output.record(symbol: .node(AnySyntaxIdentity(d)))
    output.endDeclaration()
  }

  /// Demangles the link of a declaration chain introduced by `o` from `source`.
  ///
  /// The result is the entity introduced by `o` sans qualification, unless `o` is a lookup or a
  /// reserved symbol, in which case it is the (possibly qualified) entity to which `o` refers.
  /// Either way, qualifying the result with the links that come before it in the chain is the
  /// responsibility of the caller. The result is `.error` if `o` does not introduce an entity.
  private static func takeUnqualifiedDeclaration(
    _ o: ManglingOperator, from source: inout DemanglingContext
  ) -> DemangledEntity {
    switch o {
    case .lookup:
      entityOrError(source.takeLookupReference())
    case .lookupRelative:
      .relative
    case .reserved:
      entityOrError(source.takeReserved())
    case .associatedTypeDeclaration:
      takeUnqualifiedEntity(from: &source)
    case .enumCaseDeclaration:
      takeUnqualifiedEntity(from: &source)
    case .enumDeclaration:
      takeUnqualifiedEntity(from: &source)
    case .bindingDeclaration:
      takeBindingDeclaration(from: &source)
    case .conformanceDeclaration:
      takeConformanceDeclaration(from: &source)
    case .extensionDeclaration:
      takeExtensionDeclaration(from: &source)
    case .functionDeclaration:
      takeFunctionDeclaration(static: false, from: &source)
    case .staticFunctionDeclaration:
      takeFunctionDeclaration(static: true, from: &source)
    case .functionBundleDeclaration:
      takeFunctionBundleDeclaration(from: &source)
    case .initializerDeclaration:
      takeInitializerDeclaration(from: &source)
    case .synthesizedFunctionDeclaration:
      takeSynthesizedFunctionDeclaration(from: &source)
    case .implementationDeclaration:
      takeImplementationDeclaration(from: &source)
    case .existentializedDeclaration:
      takeExistentializedDeclaration(from: &source)
    case .typeWitnessConstructorDeclaration:
      takeTypeWitnessConstructorDeclaration(from: &source)
    case .appliedDeclaration:
      takeTaggedEntity(from: &source, { (e, i) in .applied(e, i) })
    case .slideDeclaration:
      takeTaggedEntity(from: &source, { (e, i) in .slide(e, i) })
    case .plateauDeclaration:
      takeTaggedEntity(from: &source, { (e, i) in .plateau(e, i) })
    case .genericParameterDeclaration:
      takeUnqualifiedEntity(from: &source)
    case .importDeclaration:
      takeUnqualifiedEntity(from: &source)
    case .parameterDeclaration:
      takeUnqualifiedEntity(from: &source)
    case .structDeclaration:
      takeUnqualifiedEntity(from: &source)
    case .typeAliasDeclaration:
      takeUnqualifiedEntity(from: &source)
    case .traitDeclaration:
      takeUnqualifiedEntity(from: &source)
    case .variableDeclaration:
      takeUnqualifiedEntity(from: &source)
    case .variantDeclaration:
      takeVariantDeclaration(from: &source)
    case .anonymousScope:
      takeAnonymousScope(from: &source)
    case .module:
      takeModule(from: &source)
    case .sourceFile:
      takeSourceFile(from: &source)
    case .virtualSourceFile:
      takeVirtualSourceFile(from: &source)
    default:
      .error
    }
  }

  /// Demangles a (possibly qualified) entity from `source`.
  private static func takeEntity(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    var qualifiedEntity: DemangledEntity? = nil

    while let o = source.takeOperator() {
      let demangled = takeUnqualifiedDeclaration(o, from: &source)
      if demangled == .error { return .error }

      qualifiedEntity =
        if let q = qualifiedEntity {
          .qualified(head: demangled, previous: q)
        } else {
          demangled
        }

      // Record that we've seen `demangled`.
      if o != .lookup && o != .lookupRelative && o != .reserved {
        source.record(symbol: .entity(qualifiedEntity!))
      }

      // Stop if we can't continue, or if the next operator is surely not part of the current
      // entity.
      guard let n = source.peekOperator() else {
        break
      }

      if n == .declarationEnd {
        _ = source.takeOperator()
        break
      } else if n.endsDeclarationChain {
        break
      }
    }

    return qualifiedEntity ?? .error
  }

  /// Writes the mangled qualification of `n` to `output`.
  private mutating func appendQualification<T: SyntaxIdentity>(
    of n: T, to output: inout ManglingContext
  ) {
    // Find the prefix of the qualification that should be mangled as a reference.
    let p = program.parent(containing: n)

    var qs: [ScopeIdentity] = []
    var rootedAtExisting = false
    for s in program.scopes(from: p) {
      if output.addIf(referenceable: s) {
        rootedAtExisting = true
        break
      }
      qs.append(s)
    }

    // Write the mangled representation of the qualification's suffix.
    if !rootedAtExisting {
      // Modules aren't scopes in the AST, so add it manually.
      append(module: p.module, to: &output)
    }
    for s in qs.reversed() {
      append(scope: s, to: &output)
    }
  }

  /// Writes the mangled representation of `d` sans qualification to `output`.
  private mutating func append<T: Declaration>(
    unqualified d: T.ID, to output: inout ManglingContext
  ) {
    switch SyntaxTag(T.self) {
    case AssociatedTypeDeclaration.self:
      output.add(operator: .associatedTypeDeclaration)
    case EnumCaseDeclaration.self:
      output.add(operator: .enumCaseDeclaration)
    case EnumDeclaration.self:
      output.add(operator: .enumDeclaration)
    case GenericParameterDeclaration.self:
      output.add(operator: .genericParameterDeclaration)
    case ImportDeclaration.self:
      output.add(operator: .importDeclaration)
    case ParameterDeclaration.self:
      output.add(operator: .parameterDeclaration)
    case StructDeclaration.self:
      output.add(operator: .structDeclaration)
    case TraitDeclaration.self:
      output.add(operator: .traitDeclaration)
    case TypeAliasDeclaration.self:
      output.add(operator: .typeAliasDeclaration)
    case VariableDeclaration.self:
      output.add(operator: .variableDeclaration)
    default:
      unreachable()
    }
    output.add(string: program.name(of: DeclarationIdentity(d))!.identifier)
  }

  /// Demangles an unqualified entity declaration from `source`.
  private static func takeUnqualifiedEntity(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    source.takeString().map { .scope($0) } ?? .error
  }

  /// Writes the mangled representation of `d` sans qualification to `output`.
  private mutating func append(
    unqualified d: BindingDeclaration.ID, to output: inout ManglingContext
  ) {
    output.add(operator: .bindingDeclaration)
    output.add(items: program.names(introducedBy: d)) { (o, n) in
      append(name: n, to: &o)
    }
  }

  /// Demangles a binding declaration from `source`.
  private static func takeBindingDeclaration(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    if let names =
      source.takeItems(takingEachWith: { (s) in
        takeName(from: &s)
      }) {
      return .binding(names: names)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `m` to `output`.
  private mutating func append(module m: Module.ID, to output: inout ManglingContext) {
    if output.addIf(reservedOrRecorded: .module(m)) { return }
    output.add(operator: .module)
    output.add(string: program[m].name.description)
    output.record(symbol: .module(m))
  }

  /// Demangles a module declaration from `source`.
  private static func takeModule(from source: inout DemanglingContext) -> DemangledEntity {
    source.takeString().map({ (s) in .module(s) }) ?? .error
  }

  /// Writes the mangled representation of `s` to `output`.
  private mutating func append(scope s: ScopeIdentity, to output: inout ManglingContext) {
    if output.addIf(reservedOrRecorded: s.asSymbol) { return }

    let q = output.record(qualification: s)

    // Does `s` point to regular scope?
    if let n = s.node {
      switch program.tag(of: n) {
      case Block.self:
        append(anonymous: s, to: &output)
      case If.self:
        append(anonymous: s, to: &output)
      case ConformanceDeclaration.self:
        append(conformance: ConformanceDeclaration.ID(uncheckedFrom: n.erased), to: &output)
      case EnumDeclaration.self:
        append(unqualified: EnumDeclaration.ID(uncheckedFrom: n.erased), to: &output)
      case EnumCaseDeclaration.self:
        append(unqualified: EnumCaseDeclaration.ID(uncheckedFrom: n.erased), to: &output)
      case ExtensionDeclaration.self:
        append(extension: ExtensionDeclaration.ID(uncheckedFrom: n.erased), to: &output)
      case FunctionDeclaration.self:
        append(function: FunctionDeclaration.ID(uncheckedFrom: n.erased), to: &output)
      case FunctionBundleDeclaration.self:
        append(functionBundle: FunctionBundleDeclaration.ID(uncheckedFrom: n.erased), to: &output)
      case StructDeclaration.self:
        append(unqualified: StructDeclaration.ID(uncheckedFrom: n.erased), to: &output)
      case TraitDeclaration.self:
        append(unqualified: TraitDeclaration.ID(uncheckedFrom: n.erased), to: &output)
      case TypeAliasDeclaration.self:
        append(unqualified: TypeAliasDeclaration.ID(uncheckedFrom: n.erased), to: &output)
      case VariantDeclaration.self:
        append(variant: VariantDeclaration.ID(uncheckedFrom: n.erased), to: &output)
      default:
        program.unexpected(n)
      }
    }

    // `s` points to a translation unit.
    else {
      precondition(s.isFile)
      append(translationUnit: s.file, to: &output)
    }
    _ = output.record(qualification: q)
    output.record(symbol: s.asSymbol)
  }

  /// Writes the mangled representation of `d` to `output`.
  private mutating func append(anonymous d: ScopeIdentity, to output: inout ManglingContext) {
    output.add(operator: .anonymousScope)
    output.add(integer: UInt64(d.node!.bits))
  }

  /// Demangles an anonymous scope from `source`.
  private static func takeAnonymousScope(from source: inout DemanglingContext) -> DemangledEntity {
    source.takeUInt64().map({ (n) in .anonymousScope(n) }) ?? .error
  }

  /// Writes the mangled representation of `d` to `output`.
  private mutating func append(
    conformance d: ConformanceDeclaration.ID, to output: inout ManglingContext
  ) {
    output.add(operator: .conformanceDeclaration)
    append(typeOf: DeclarationIdentity(d), to: &output)
    output.add(items: program[d].contextParameters.usings) { (o, u) in
      append(decl: u, to: &o)
    }
  }

  /// Demangles a conformance declaration from `source`.
  private static func takeConformanceDeclaration(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    let t = takeType(from: &source)
    if let usings =
      source.takeItems(takingEachWith: { (s) -> DemangledEntity in
        takeEntity(from: &s)
      }) {
      return .conformanceDeclaration(type: t, usings: usings)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `d` to `output`.
  private mutating func append(
    extension d: ExtensionDeclaration.ID, to output: inout ManglingContext
  ) {
    output.add(operator: .extensionDeclaration)
    append(typeOf: d, to: &output)
    output.add(items: program[d].contextParameters.usings) { (o, u) in
      append(decl: u, to: &o)
    }
  }

  /// Demangles an extension declaration from `source`.
  private static func takeExtensionDeclaration(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    let t = takeType(from: &source)
    if let usings =
      source.takeItems(takingEachWith: { (s) -> DemangledEntity in
        takeEntity(from: &s)
      }) {
      return .extensionDeclaration(type: t, usings: usings)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `d` to `output`.
  private mutating func append(
    function d: FunctionDeclaration.ID,
    to output: inout ManglingContext
  ) {
    // If the function is anonymous, just encode a unique ID.
    guard let n = program.name(of: DeclarationIdentity(d)) else {
      append(anonymous: ScopeIdentity(node: d), to: &output)
      return
    }

    output.add(operator: program.isStatic(d) ? .staticFunctionDeclaration : .functionDeclaration)
    append(name: n, to: &output)
    append(typeOf: d, to: &output)
  }

  /// Demangles a function declaration from `source`.
  private static func takeFunctionDeclaration(
    static isStatic: Bool, from source: inout DemanglingContext
  ) -> DemangledEntity {
    if let n = takeName(from: &source) {
      let t = takeType(from: &source)
      return .functionDeclaration(name: n, type: t, isStatic: isStatic)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `d` to `output`.
  private mutating func append(
    functionBundle d: FunctionBundleDeclaration.ID, to output: inout ManglingContext
  ) {
    // If the function bundle is anonymous, just encode a unique ID.
    guard let n = program.name(of: DeclarationIdentity(d)) else {
      append(anonymous: ScopeIdentity(node: d), to: &output)
      return
    }

    output.add(operator: .functionBundleDeclaration)
    append(name: n, to: &output)
    append(typeOf: d, to: &output)
  }

  /// Demangles a function bundle declaration from `source`.
  private static func takeFunctionBundleDeclaration(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    if let n = takeName(from: &source) {
      let t = takeType(from: &source)
      return .functionBundleDeclaration(name: n, type: t)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `d` to `output`.
  private mutating func append(variant d: VariantDeclaration.ID, to output: inout ManglingContext) {
    output.add(operator: .variantDeclaration)
    output.add(base64Digit: program[d].effect.value)
  }

  /// Demangles a variant declaration from `source`.
  private static func takeVariantDeclaration(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    if let d = source.takeBase64Digit(),
      let v = AccessEffect(rawValue: d.rawValue) {
      return .variant(v)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `file` to `output`.
  private mutating func append(
    translationUnit file: SourceFile.ID, to output: inout ManglingContext
  ) {
    switch program[file].source.name {
    case .local(let u):
      // Note: assumes all files in a module have a different base name.
      output.add(operator: .sourceFile)
      output.add(string: u.deletingPathExtension().lastPathComponent)
    case .virtual(let u):
      output.add(operator: .virtualSourceFile)
      output.add(string: u.absoluteString)
    }
  }

  /// Demangles a source file from `source`.
  private static func takeSourceFile(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    source.takeString().map({ (s) in .sourceFile(s) }) ?? .error
  }

  /// Demangles a virtual source file from `source`.
  private static func takeVirtualSourceFile(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    source.takeString().map({ (s) in .virtualSourceFile(s) }) ?? .error
  }

  /// Writes the mangled representation of `s` to `output`.
  private mutating func append(
    function s: IRFunction.Name, to output: inout ManglingContext
  ) {
    switch s {
    case .lowered(let d):
      // Note: no wrapping operator needed; demangling assumes that an entity without a wrapping
      // operator is .lowered.
      append(decl: d, to: &output)
    case .initializer(let d):
      output.add(operator: .initializerDeclaration)
      append(decl: .init(d), to: &output)
      output.endDeclaration()
    case .synthesized(let d, let a):
      output.add(operator: .synthesizedFunctionDeclaration)
      append(decl: d, to: &output)
      append(typeArguments: a, to: &output)
      output.endDeclaration()
    case .implementation(let d, let c, let a):
      output.add(operator: .implementationDeclaration)
      append(decl: d, to: &output)
      append(conformance: c, to: &output)
      append(typeArguments: a, to: &output)
      output.endDeclaration()
    case .existentialized(let s):
      output.add(operator: .existentializedDeclaration)
      append(function: s, to: &output)
      output.endDeclaration()
    case .typeWitnessConstructor(let t):
      output.add(operator: .typeWitnessConstructorDeclaration)
      append(type: t.erased, to: &output)
      output.endDeclaration()
    case .applied(let s, let n):
      append(.appliedDeclaration, tagging: s, with: n, to: &output)
      output.endDeclaration()
    case .slide(let s, let n):
      append(.slideDeclaration, tagging: s, with: n, to: &output)
      output.endDeclaration()
    case .plateau(let s, let n):
      append(.plateauDeclaration, tagging: s, with: n, to: &output)
      output.endDeclaration()
    }
  }

  /// Writes an application of `o` tagging `n` with `i` to `output`.
  private mutating func append(
    _ o: ManglingOperator, tagging n: IRFunction.Name, with i: Int,
    to output: inout ManglingContext
  ) {
    output.add(operator: o)
    append(function: n, to: &output)
    output.add(integer: i)
  }

  /// Demangles an initializer declaration from `source`.
  private static func takeInitializerDeclaration(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    .initializer(takeEntity(from: &source))
  }

  /// Demangles a synthesized function declaration from `source`.
  private static func takeSynthesizedFunctionDeclaration(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    let e = takeEntity(from: &source)
    if let a = takeTypeArguments(from: &source) {
      return .synthesizedFunction(e, a)
    } else {
      return .error
    }
  }

  /// Demangles an implementation declaration from `source`.
  private static func takeImplementationDeclaration(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    let e = takeEntity(from: &source)
    if source.takeOperator() != .conformanceDeclaration { return .error }
    let c = takeConformanceDeclaration(from: &source)
    if let a = takeTypeArguments(from: &source) {
      return .implementation(e, c, a)
    } else {
      return .error
    }
  }

  /// Demangles an existentialized declaration from `source`.
  private static func takeExistentializedDeclaration(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    .existentialized(takeEntity(from: &source))
  }

  /// Demangles a type witness constructor declaration from `source`.
  private static func takeTypeWitnessConstructorDeclaration(
    from source: inout DemanglingContext
  ) -> DemangledEntity {
    .typeWitnessConstructor(takeType(from: &source))
  }

  /// Returns the result of `make` applied to a demangled entity followed by a tag.
  private static func takeTaggedEntity(
    from source: inout DemanglingContext, _ make: (DemangledEntity, Int) -> DemangledEntity
  ) -> DemangledEntity {
    let e = takeEntity(from: &source)
    return source.takeInt().map({ (i) in make(e, i) }) ?? .error
  }

  /// Writes the mangled representation of `s` to `output`.
  private mutating func append(global s: IRGlobal.Name, to output: inout ManglingContext) {
    // Note: no symbol needed; we assume it's a lowered global.
    switch s {
    case .lowered(let d):
      append(decl: .init(d), to: &output)
    case .witness(let t):
      append(type: t, to: &output)
    }
  }

  /// Writes the mangled representation of `s` to `output`.
  private mutating func append(table s: IRWitnessTable, to output: inout ManglingContext) {
    output.add(operator: .witnessTable)
    append(type: s.witnessType, to: &output)
  }

  /// Demangles a witness table from `source`.
  private static func takeWitnessTable(from source: inout DemanglingContext) -> DemangledSymbol {
    let t = takeType(from: &source)
    return .witnessTable(t)
  }

  /// Writes the mangled representation of `d`'s type to `output`.
  private mutating func append<T: SyntaxIdentity>(typeOf d: T, to output: inout ManglingContext) {
    append(type: program.type(assignedTo: d), to: &output)
  }

  /// Writes the mangled representation of `s` to `output`.
  private mutating func append(type s: AnyTypeIdentity, to output: inout ManglingContext) {
    if output.addIf(reservedOrRecorded: .type(s)) { return }

    let a = program.types[s]
    switch a {
    case let t as Arrow:
      append(arrow: t, to: &output)
    case let t as AssociatedType:
      append(associatedType: t, to: &output)
    case let t as Bundle:
      append(bundle: t, to: &output)
    case let t as Enum:
      append(enum: t, to: &output)
    case let t as EqualityWitness:
      append(equalityWitness: t, to: &output)
    case let t as FunctionPointer:
      append(functionPointer: t, to: &output)
    case let t as GenericParameter:
      append(genericParameter: t, to: &output)
    case let t as Implication:
      append(implication: t, to: &output)
    case let t as LiteralType:
      append(literalType: t, to: &output)
    case let t as MachineType:
      append(machine: t, to: &output)
    case let t as Metakind:
      append(metakind: t, to: &output)
    case let t as Metatype:
      append(metatype: t, to: &output)
    case let t as OpaqueType:
      append(opaque: t, to: &output)
    case let t as RemoteType:
      append(remote: t, to: &output)
    case let t as Struct:
      append(struct: t, to: &output)
    case let t as Trait:
      append(trait: t, to: &output)
    case let t as Tuple:
      append(tuple: t, to: &output)
    case let t as TypeAlias:
      append(typeAlias: t, to: &output)
    case let t as TypeApplication:
      append(typeApplication: t, to: &output)
    case let t as TypeWitness:
      append(typeWitness: t, to: &output)
    case let t as UniversalType:
      append(universal: t, to: &output)
    default:
      unreachable()
    }
    output.record(symbol: .type(s))
  }

  /// Demangles a type from `source`.
  private static func takeType(from source: inout DemanglingContext) -> DemangledType {
    guard let o = source.takeOperator() else { return .error }
    let demangled: DemangledType

    switch o {
    case .lookupType:
      demangled = typeOrError(source.takeLookupReference())
    case .reservedType:
      demangled = typeOrError(source.takeReserved())
    case .arrowType:
      demangled = takeArrowType(from: &source)
    case .associatedType:
      demangled = takeAssociatedType(from: &source)
    case .bundleType:
      demangled = takeBundle(from: &source)
    case .enumType:
      demangled = takeEnum(from: &source)
    case .equalityWitnessType:
      demangled = takeEqualityWitness(from: &source)
    case .functionPointerType:
      demangled = takeFunctionPointerType(from: &source)
    case .genericParameterConformerType:
      demangled = takeGenericParameterConformerType(from: &source)
    case .genericParameterUserType:
      demangled = takeGenericParameterUserType(from: &source)
    case .genericParameterNthType:
      demangled = takeGenericParameterNthType(from: &source)
    case .implicationType:
      demangled = takeImplicationType(from: &source)
    case .literalIntegerType:
      demangled = .integerLiteral
    case .literalFloatType:
      demangled = .floatLiteral
    case .machineIntegerType:
      demangled = takeMachineIntegerType(from: &source)
    case .machineFloatType:
      demangled = takeMachineFloatType(from: &source)
    case .machinePointerType:
      demangled = .machine(.ptr)
    case .machineWordType:
      demangled = .machine(.word)
    case .metakindType:
      demangled = takeMetakindType(from: &source)
    case .metatypeType:
      demangled = takeMetatypeType(from: &source)
    case .opaquePayloadType:
      demangled = takeOpaquePayloadType(from: &source)
    case .opaqueEnvironmentType:
      demangled = takeOpaqueEnvironmentType(from: &source)
    case .remoteType:
      demangled = takeRemoteType(from: &source)
    case .structType:
      demangled = takeStruct(from: &source)
    case .traitType:
      demangled = takeTrait(from: &source)
    case .tupleProductType:
      demangled = takeTupleProductType(from: &source)
    case .tupleBufferType:
      demangled = takeTupleBufferType(from: &source)
    case .typeAliasType:
      demangled = takeTypeAlias(from: &source)
    case .typeApplicationType:
      demangled = takeTypeApplication(from: &source)
    case .typeWitnessType:
      demangled = takeTypeWitness(from: &source)
    case .universalType:
      demangled = takeUniversalType(from: &source)
    default:
      demangled = .error
    }

    // Record that we've seen `demangled`.
    if o != .lookupType && o != .lookupRelative && o != .reservedType {
      source.record(symbol: .type(demangled))
    }

    return demangled
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(arrow t: Arrow, to output: inout ManglingContext) {
    output.add(operator: .arrowType)
    output.add(base64Digit: t.style)
    output.add(base64Digit: t.effect)
    append(type: t.environment, to: &output)
    output.add(items: t.inputs) { (o, i) in
      o.add(string: i.label ?? "")
      append(type: i.type, to: &o)
    }
    append(type: t.output, to: &output)
  }

  /// Demangles an arrow type from `source`.
  private static func takeArrowType(from source: inout DemanglingContext) -> DemangledType {
    if
      let c = source.take(Call.Style.self),
      let a = source.take(AccessEffect.self),
      let e = Optional.some(takeType(from: &source)),
      let inputs = source.takeItems(takingEachWith: { (s) in takeParameter(from: &s) }) {
      let output = takeType(from: &source)
      return .arrow(style: c, effect: a, environment: e, inputs: inputs, output: output)
    } else {
      return .error
    }
  }

  /// Demangles a parameter or tuple element from `stream`.
  private static func takeParameter(
    from stream: inout DemanglingContext
  ) -> DemangledType.Parameter? {
    guard let l = stream.takeString() else { return nil }
    let t = takeType(from: &stream)
    return .init(label: l.isEmpty ? nil : l, type: t)
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(associatedType t: AssociatedType, to output: inout ManglingContext) {
    output.add(operator: .associatedType)
    append(decl: DeclarationIdentity(t.declaration), to: &output)
    append(type: t.qualification.type, to: &output)
  }

  /// Demangles an associated type from `source`.
  private static func takeAssociatedType(from source: inout DemanglingContext) -> DemangledType {
    let d = takeEntity(from: &source)
    let n = takeType(from: &source)
    return .associatedType(declaration: d, type: n)
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(bundle t: Bundle, to output: inout ManglingContext) {
    output.add(operator: .bundleType)
    append(type: t.shape.erased, to: &output)
    output.add(base64Digit: t.variants.rawValue)
  }

  /// Demangles a bundle type from `source`.
  private static func takeBundle(from source: inout DemanglingContext) -> DemangledType {
    let s = takeType(from: &source)
    if let v = source.takeBase64Digit() {
      return .bundle(shape: s, variants: AccessEffectSet(rawValue: v.rawValue))
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(enum t: Enum, to output: inout ManglingContext) {
    output.add(operator: .enumType)
    append(decl: DeclarationIdentity(t.declaration), to: &output)
  }

  /// Demangles an enum from `source`.
  private static func takeEnum(from source: inout DemanglingContext) -> DemangledType {
    return .enumType(takeEntity(from: &source))
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(
    equalityWitness t: EqualityWitness, to output: inout ManglingContext
  ) {
    output.add(operator: .equalityWitnessType)
    append(type: t.lhs, to: &output)
    append(type: t.rhs, to: &output)
  }

  /// Demangles an equality witness from `source`.
  private static func takeEqualityWitness(from source: inout DemanglingContext) -> DemangledType {
    let lhs = takeType(from: &source)
    let rhs = takeType(from: &source)
    return .equalityWitness(lhs, rhs)
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(
    functionPointer t: FunctionPointer, to output: inout ManglingContext
  ) {
    output.add(operator: .functionPointerType)
    output.add(items: t.inputs) { (o, i) in
      append(type: i, to: &o)
    }
    append(type: t.output, to: &output)
  }

  /// Demangles a function pointer type from `source`.
  private static func takeFunctionPointerType(
    from source: inout DemanglingContext
  ) -> DemangledType {
    if let inputs = source.takeItems(takingEachWith: { (s) in takeType(from: &s) }) {
      let output = takeType(from: &source)
      return .functionPointer(inputs: inputs, output: output)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(
    genericParameter t: GenericParameter, to output: inout ManglingContext
  ) {
    switch t {
    case .conformer(let d, _):
      output.add(operator: .genericParameterConformerType)
      append(decl: DeclarationIdentity(d), to: &output)
    case .user(let d, _):
      output.add(operator: .genericParameterUserType)
      append(decl: DeclarationIdentity(d), to: &output)
    case .nth(let n, _):
      output.add(operator: .genericParameterNthType)
      output.add(integer: Int(n))
    }
  }

  /// Demangles a generic parameter conformer type from `source`.
  private static func takeGenericParameterConformerType(
    from source: inout DemanglingContext
  ) -> DemangledType {
    let d = takeEntity(from: &source)
    return .genericParameterConformer(declaration: d)
  }

  /// Demangles a generic parameter user type from `source`.
  private static func takeGenericParameterUserType(
    from source: inout DemanglingContext
  ) -> DemangledType {
    let d = takeEntity(from: &source)
    return .genericParameterUser(declaration: d)
  }

  /// Demangles a generic parameter nth type from `source`.
  private static func takeGenericParameterNthType(
    from source: inout DemanglingContext
  ) -> DemangledType {
    if let n = source.takeInt() {
      return .genericParameterNth(index: n)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(implication t: Implication, to output: inout ManglingContext) {
    output.add(operator: .implicationType)
    output.add(items: t.usings) { (o, u) in
      append(type: u, to: &o)
    }
    append(type: t.head, to: &output)
  }

  /// Demangles an implication type from `source`.
  private static func takeImplicationType(
    from source: inout DemanglingContext
  ) -> DemangledType {
    if let usings = source.takeItems(takingEachWith: { (s) in takeType(from: &s) }) {
      let head = takeType(from: &source)
      return .implication(usings: usings, head: head)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(literalType t: LiteralType, to output: inout ManglingContext) {
    switch t {
    case .integer:
      output.add(operator: .literalIntegerType)
    case .float:
      output.add(operator: .literalFloatType)
    }
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(machine t: MachineType, to output: inout ManglingContext) {
    switch t {
    case .i(let width):
      output.add(operator: .machineIntegerType)
      output.add(integer: Int(width))
    case .word:
      output.add(operator: .machineWordType)
    case .float16:
      output.add(operator: .machineFloatType)
      output.add(integer: 16)
    case .float32:
      output.add(operator: .machineFloatType)
      output.add(integer: 32)
    case .float64:
      output.add(operator: .machineFloatType)
      output.add(integer: 64)
    case .float128:
      output.add(operator: .machineFloatType)
      output.add(integer: 128)
    case .ptr:
      output.add(operator: .machinePointerType)
    }
  }

  /// Demangles a machine integer type from `source`.
  private static func takeMachineIntegerType(
    from source: inout DemanglingContext
  ) -> DemangledType {
    return source.takeInt().map({ (n) in .machine(.i(UInt8(truncatingIfNeeded: n))) }) ?? .error
  }

  /// Demangles a machine float type from `source`.
  private static func takeMachineFloatType(
    from source: inout DemanglingContext
  ) -> DemangledType {
    switch source.takeInt() {
    case .some(16):
      return .machine(.float16)
    case .some(32):
      return .machine(.float32)
    case .some(64):
      return .machine(.float64)
    case .some(128):
      return .machine(.float128)
    default:
      return .error
    }
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(metakind t: Metakind, to output: inout ManglingContext) {
    output.add(operator: .metakindType)
    append(kind: t.inhabitant, to: &output)
  }

  /// Demangles a metakind from `stream`.
  private static func takeMetakindType(from source: inout DemanglingContext) -> DemangledType {
    takeKind(from: &source).map({ (k) in .metakind(k) }) ?? .error
  }

  /// Writes the mangled representation of `k` to `output`.
  private mutating func append(kind k: Kind, to output: inout ManglingContext) {
    output.add(integer: k.rawValue)
  }

  /// Demangles a kind from `source`.
  private static func takeKind(from source: inout DemanglingContext) -> Kind? {
    guard let i = source.takeUInt32() else { return nil }
    return Kind(rawValue: i)
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(metatype t: Metatype, to output: inout ManglingContext) {
    output.add(operator: .metatypeType)
    append(type: t.inhabitant, to: &output)
  }

  /// Demangles a metatype from `stream`.
  private static func takeMetatypeType(from source: inout DemanglingContext) -> DemangledType {
    .metatype(takeType(from: &source))
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(opaque t: OpaqueType, to output: inout ManglingContext) {
    switch t {
    case .environment(let d):
      output.add(operator: .opaqueEnvironmentType)
      append(decl: d, to: &output)
    case .payload(let d):
      output.add(operator: .opaquePayloadType)
      append(decl: .init(d), to: &output)
    }
  }

  /// Demangles an opaque environment type from `stream`.
  private static func takeOpaquePayloadType(
    from source: inout DemanglingContext
  ) -> DemangledType {
    .opaque(takeEntity(from: &source))
  }

  /// Demangles an opaque environment type from `stream`.
  private static func takeOpaqueEnvironmentType(
    from source: inout DemanglingContext
  ) -> DemangledType {
    .opaque(takeEntity(from: &source))
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(remote t: RemoteType, to output: inout ManglingContext) {
    output.add(operator: .remoteType)
    append(type: t.projectee, to: &output)
    output.add(base64Digit: t.access)
  }

  /// Demangles a remote type from `stream`.
  private static func takeRemoteType(from source: inout DemanglingContext) -> DemangledType {
    let t = takeType(from: &source)
    if let a = source.take(AccessEffect.self) {
      return .remote(t, a)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(struct t: Struct, to output: inout ManglingContext) {
    output.add(operator: .structType)
    append(decl: DeclarationIdentity(t.declaration), to: &output)
  }

  /// Demangles a struct type from `stream`.
  private static func takeStruct(from source: inout DemanglingContext) -> DemangledType {
    let e = takeEntity(from: &source)
    return .structType(e)
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(trait t: Trait, to output: inout ManglingContext) {
    output.add(operator: .traitType)
    append(decl: DeclarationIdentity(t.declaration), to: &output)
  }

  /// Demangles a trait type from `stream`.
  private static func takeTrait(from source: inout DemanglingContext) -> DemangledType {
    let e = takeEntity(from: &source)
    return .traitType(e)
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(tuple t: Tuple, to output: inout ManglingContext) {
    switch t.representation {
    case .product(let ms):
      output.add(operator: .tupleProductType)
      output.add(integer: ms.count)
      for m in ms {
        append(type: m, to: &output)
      }

    case .buffer(let e, let n):
      output.add(operator: .tupleBufferType)
      output.add(integer: n)
      append(type: e, to: &output)
    }
  }

  /// Demangles a tuple product type from `stream`.
  private static func takeTupleProductType(from source: inout DemanglingContext) -> DemangledType {
    guard let n = source.takeInt() else { return .error }
    var ms: [DemangledType] = .init(minimumCapacity: n)
    for _ in 0 ..< n {
      ms.append(takeType(from: &source))
    }
    return .tupleType(ms)
  }

  /// Demangles a tuple buffer type from `stream`.
  private static func takeTupleBufferType(from source: inout DemanglingContext) -> DemangledType {
    guard let n = source.takeInt() else { return .error }
    let e = takeType(from: &source)
    return .tupleType(.init(repeating: e, count: n))
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(typeAlias t: TypeAlias, to output: inout ManglingContext) {
    output.add(operator: .typeAliasType)
    append(decl: DeclarationIdentity(t.declaration), to: &output)
    append(type: t.aliasee, to: &output)
  }

  /// Demangles a type alias from `source`.
  private static func takeTypeAlias(from source: inout DemanglingContext) -> DemangledType {
    let d = takeEntity(from: &source)
    let t = takeType(from: &source)
    return .typeAlias(declaration: d, aliasee: t)
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(
    typeApplication t: TypeApplication,
    to output: inout ManglingContext
  ) {
    output.add(operator: .typeApplicationType)
    append(type: t.abstraction, to: &output)
    append(typeArguments: t.arguments, to: &output)
  }

  /// Demangles an application type from `source`.
  private static func takeTypeApplication(from source: inout DemanglingContext) -> DemangledType {
    let t = takeType(from: &source)
    if let a = takeTypeArguments(from: &source) {
      return .typeApplication(abstraction: t, arguments: a)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(
    typeWitness t: TypeWitness,
    to output: inout ManglingContext
  ) {
    output.add(operator: .typeWitnessType)
  }

  /// Demangles a type witness type from `source`.
  private static func takeTypeWitness(from source: inout DemanglingContext) -> DemangledType {
    return .typeWitness
  }

  /// Writes the mangled representation of `a` to `output`.
  private mutating func append(typeArguments a: TypeArguments, to output: inout ManglingContext) {
    output.add(items: a.elements) { (o, e) in
      append(type: e.value, to: &o)
    }
  }

  /// Demangles type arguments from `source`.
  private static func takeTypeArguments(
    from source: inout DemanglingContext
  ) -> [DemangledType]? {
    source.takeItems(takingEachWith: takeType(from:))
  }

  /// Writes the mangled representation of `t` to `output`.
  private mutating func append(universal t: UniversalType, to output: inout ManglingContext) {
    output.add(operator: .universalType)
    output.add(items: t.parameters) { (o, p) in
      append(type: p.erased, to: &o)
    }
    append(type: t.head, to: &output)
  }

  /// Demangles a universal type from `source`.
  private static func takeUniversalType(from source: inout DemanglingContext) -> DemangledType {
    if let p = source.takeItems(takingEachWith: { (s) in takeType(from: &s) }) {
      let h = takeType(from: &source)
      return .universalType(parameters: p, head: h)
    } else {
      return .error
    }
  }

  /// Writes the mangled representation of `name` to `output`.
  private mutating func append(name: Name, to output: inout ManglingContext) {
    // Only encode notation and introducer; labels are encoded in types.
    // Encode the presence of introducer in the tag.
    var tag = UInt8(name.notation.rawValue)
    if name.introducer != nil { tag = tag | 0x20 }
    output.add(base64Digit: tag)
    if let i = name.introducer {
      output.add(base64Digit: i)
    }
    output.add(string: name.identifier)
  }

  /// Demangles a name from `source`.
  private static func takeName(from source: inout DemanglingContext) -> Name? {
    guard let tag = source.take(Base64Digit.self)?.rawValue else { return nil }
    let hasIntroducer = (tag & 0x20) != 0
    let notation = OperatorNotation(rawValue: tag & 0x1F)
    let introducer = hasIntroducer
      ? source.take(Base64Digit.self).flatMap { (d) in AccessEffect(rawValue: d.rawValue) }
      : nil
    if let identifier = source.takeString(), let notation = notation {
      return Name(identifier: identifier, notation: notation, introducer: introducer)
    } else {
      return nil
    }
  }

  /// Returns the entity in `s` if it is an entity, or `.error` otherwise.
  private static func entityOrError(_ s: DemangledSymbol?) -> DemangledEntity {
    if case .some(.entity(let e)) = s {
      return e
    } else {
      return .error
    }
  }

  /// Returns the type in `s` if it is a type, or `.error` otherwise.
  private static func typeOrError(_ s: DemangledSymbol?) -> DemangledType {
    if case .some(.type(let t)) = s {
      return t
    } else {
      return .error
    }
  }

}

extension ManglingEncoding {

  /// Prefix of all mangled Hylo symbols.
  internal static let manglingPrefix = "$h"

}

extension ScopeIdentity {

  /// The mangling symbol corresponding to `self`.
  internal var asSymbol: MangledSymbol {
    isFile ? .fileScope(self) : .node(node!)
  }

}

extension ManglingOperator {

  /// `true` iff a declaration chain surely ends before `self`.
  internal var endsDeclarationChain: Bool {
    self == .reserved || self == .module || self == .lookupRelative || self == .declarationEnd ||
      !self.isEntityOperator
  }

}
