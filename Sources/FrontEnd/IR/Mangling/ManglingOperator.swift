/// Short identifier specifying how to interpret the next fragment of mangled data.
internal enum ManglingOperator: String, CaseIterable, Sendable {

  // Convention: operator strings are matching regex "[a-z]*[A-Z]"

  /// Starts a lookup of a previously mangled symbol.
  case lookup = "K"

  /// Starts a lookup of a previously mangled type.
  case lookupType = "L"

  /// Starts a lookup to the current qualification.
  case lookupRelative = "rK"

  /// Starts a reserved symbol identifier.
  case reserved = "R"

  /// Starts a reserved type identifier.
  case reservedType = "tR"

  /// Symbol placed after a declaration end to ensure that whatever comes next does not appear to be
  /// part of the same qualification.
  case declarationEnd = "E"

  /// Starts an associated type declaration symbol.
  case associatedTypeDeclaration = "taD"

  /// Starts an enum case declaration symbol.
  case enumCaseDeclaration = "ecD"

  /// Starts an enum declaration symbol.
  case enumDeclaration = "eD"

  /// Starts a binding declaration symbol.
  case bindingDeclaration = "bD"

  /// Starts a conformance declaration symbol.
  case conformanceDeclaration = "cD"

  /// Starts an extension declaration symbol.
  case extensionDeclaration = "xD"

  /// Starts an import declaration symbol.
  case importDeclaration = "iD"

  /// Starts a function declaration symbol.
  case functionDeclaration = "F"

  /// Starts a static function declaration symbol.
  case staticFunctionDeclaration = "sF"

  /// Starts a function bundle declaration symbol.
  case functionBundleDeclaration = "bF"

  /// Starts an initializer declaration symbol.
  case initializerDeclaration = "iF"

  /// Starts a synthesized function declaration symbol.
  case synthesizedFunctionDeclaration = "xF"

  /// Starts a function implementation declaration symbol.
  case implementationDeclaration = "mF"

  /// Starts an existentialized function declaration symbol.
  case existentializedDeclaration = "eF"

  /// Starts a type witness constructor declaration symbol.
  case typeWitnessConstructorDeclaration = "tC"

  /// Starts the declaration of a partially applied function symbol.
  case appliedDeclaration = "aF"

  /// Starts a slide declaration symbol.
  case slideDeclaration = "lF"

  /// Starts a plateau declaration symbol.
  case plateauDeclaration = "lP"

  /// Starts a generic parameter declaration symbol.
  case genericParameterDeclaration = "G"

  /// Starts a parameter declaration symbol.
  case parameterDeclaration = "P"

  /// Starts a struct declaration symbol.
  case structDeclaration = "S"

  /// Starts a typealias declaration symbol.
  case typeAliasDeclaration = "A"

  /// Starts a trait declaration symbol.
  case traitDeclaration = "C"

  /// Starts a variable declaration symbol.
  case variableDeclaration = "V"

  /// Starts a variant declaration symbol.
  case variantDeclaration = "vD"

  /// Starts an arrow type.
  case arrowType = "lT"

  /// Starts an associated type.
  case associatedType = "aaT"

  /// Starts a bundle type.
  case bundleType = "bT"

  /// Starts an enum type.
  case enumType = "eT"

  /// Starts an equality witness type.
  case equalityWitnessType = "ewT"

  /// Starts a function pointer type.
  case functionPointerType = "fT"

  /// Starts an implication type.
  case implicationType = "iT"

  /// Starts a literal integer type.
  case literalIntegerType = "liT"

  /// Starts a literal float type.
  case literalFloatType = "lfT"

  /// Starts a machine integer type of a specific width.
  case machineIntegerType = "miT"

  /// Starts a machine float type of a specific width.
  case machineFloatType = "mfT"

  /// Starts a machine pointer type.
  case machinePointerType = "mpT"

  /// Starts a machine word type.
  case machineWordType = "mwT"

  /// Starts a generic parameter conformer type.
  case genericParameterConformerType = "gcT"

  /// Starts a generic parameter user type.
  case genericParameterUserType = "guT"

  /// Starts a generic parameter nth type.
  case genericParameterNthType = "gnT"

  /// Starts a metakind type.
  case metakindType = "mkT"

  /// Starts a metatype type.
  case metatypeType = "mT"

  /// Starts an opaque environment type.
  case opaqueEnvironmentType = "oeT"

  /// Starts an opaque enum payload type.
  case opaquePayloadType = "opT"

  /// Starts a remote type.
  case remoteType = "rT"

  /// Starts a struct type.
  case structType = "sT"

  /// Starts a trait type.
  case traitType = "cT"

  /// Starts a tuple product type.
  case tupleProductType = "tP"

  /// Starts a tuple buffer type.
  case tupleBufferType = "tB"

  /// Starts a type alias type.
  case typeAliasType = "aT"

  /// Starts a type application type.
  case typeApplicationType = "pT"

  /// Starts a type witness type.
  case typeWitnessType = "wT"

  /// Starts a universal type.
  case universalType = "uT"

  /// Starts an anonymous scope.
  case anonymousScope = "Y"

  /// Starts a module name.
  case module = "M"

  /// Starts a source file.
  case sourceFile = "U"

  /// Starts a virtual source file.
  case virtualSourceFile = "vU"

  /// Starts a witness table symbol.
  case witnessTable = "wW"

  /// Creates an instance containing the operator that prefixes `s`, if any.
  internal init?(prefixing s: Substring) {
    if s.isEmpty { return nil }

    // Short-circuiting optimization to ignore `s` when not matching the "[a-z]*[A-Z]" convention.
    var i = s.startIndex
    while s[i].isASCII && s[i].isLowercase {
      i = s.index(after: i)
      if i == s.endIndex { return nil } // Uppercase letter required before end.
    }

    if let o = ManglingOperator(rawValue: String(s[...i])) {
      self = o
    } else {
      return nil
    }
  }

  /// `true` iff `self` starts an entity declaration.
  internal var isEntityOperator: Bool {
    Self.entityOperators.contains(self)
  }

  /// `true` iff `self` is an operator that starts a type.
  internal var isTypeOperator: Bool {
    Self.typeOperators.contains(self)
  }

  /// All entity operators.
  internal static let entityOperators: [Self] = [
    .lookup,
    .lookupRelative,
    .reserved,
    .associatedTypeDeclaration,
    .enumCaseDeclaration,
    .enumDeclaration,
    .bindingDeclaration,
    .conformanceDeclaration,
    .extensionDeclaration,
    .importDeclaration,
    .functionDeclaration,
    .staticFunctionDeclaration,
    .functionBundleDeclaration,
    .initializerDeclaration,
    .synthesizedFunctionDeclaration,
    .implementationDeclaration,
    .existentializedDeclaration,
    .typeWitnessConstructorDeclaration,
    .appliedDeclaration,
    .slideDeclaration,
    .plateauDeclaration,
    .genericParameterDeclaration,
    .parameterDeclaration,
    .structDeclaration,
    .typeAliasDeclaration,
    .traitDeclaration,
    .variableDeclaration,
    .variantDeclaration,
    .anonymousScope,
    .module,
    .sourceFile,
    .virtualSourceFile,
  ]

  /// All type operators.
  internal static let typeOperators: [Self] = [
    .lookupType,
    .reservedType,
    .arrowType,
    .associatedType,
    .bundleType,
    .enumType,
    .equalityWitnessType,
    .functionPointerType,
    .implicationType,
    .literalIntegerType,
    .literalFloatType,
    .machineIntegerType,
    .machineFloatType,
    .machinePointerType,
    .machineWordType,
    .genericParameterConformerType,
    .genericParameterUserType,
    .genericParameterNthType,
    .metakindType,
    .metatypeType,
    .opaqueEnvironmentType,
    .opaquePayloadType,
    .remoteType,
    .structType,
    .traitType,
    .tupleProductType,
    .tupleBufferType,
    .typeAliasType,
    .typeApplicationType,
    .typeWitnessType,
    .universalType,
  ]

}

extension ManglingOperator: TextOutputStreamable {

  internal func write<T: TextOutputStream>(to output: inout T) {
    output.write(rawValue)
  }

}
