import OrderedCollections
import XCTest

@testable import FrontEnd

/// A collection of tests that checks mangling/demangling logic.
final class ManglingTests: XCTestCase {

  /// Tests the mangling and demangling of all kinds of types.
  func testTypes() async {
    var (p, m0) = await typeCheckedWithMinimalStandardLibrary(
      """
      public struct A {}

      public trait Provider {
        type Output
      }

      public struct C {
        type Output = Int
      }

      enum MyEnum<T> {
        case one
        case two(x: T)
      }
      """)

    testReservedTypesMangling(program: &p)
    testCoreTypesMangling(program: &p)
    testArrowTypeMangling(program: &p)
    testAssociatedTypeMangling(module: m0, program: &p)
    testEnumTypeMangling(module: m0, program: &p)
    testEqualityWitnessMangling(program: &p)
    testFunctionPointerMangling(program: &p)
    testGenericParameterMangling(module: m0, program: &p)
    testImplicationTypeMangling(program: &p)
    testLiteralTypeMangling(program: &p)
    testMachineTypeMangling(program: &p)
    testMetakindTypeMangling(program: &p)
    testOpaqueEnvironmentTypeMangling(module: m0, program: &p)
    testOpaquePayloadTypeMangling(module: m0, program: &p)
    testRemoteTypeMangling(program: &p)
    testStructTypeMangling(module: m0, program: &p)
    testTraitTypeMangling(module: m0, program: &p)
    testTupleTypeMangling(program: &p)
    testTypeApplicationMangling(module: m0, program: &p)
    testUniversalTypeMangling(program: &p)
    testTypeAliasMangling(module: m0, program: &p)
  }

  /// Tests the mangling and demangling of specific declarations.
  func testSpecificDeclarations() async {
    let (p, m0) = await typeCheckedWithMinimalStandardLibrary(
      """
      trait W { type X }

      given Void is W { type X = Void }

      enum MyEnum<T> {
        case one
        case two(x: T)
      }

      struct B<X> {
        let x: X
        public memberwise init
      }

      struct P<X, Y> {
        let x: X
        let y: Y
        public memberwise init
      }

      fun 複雑(サ a: B<Int>, シ b: P<Int, P<Bool, B<Int>>>) -> Int { Int() }
      static fun 複雑2(ス c: Int, セ: Bool) -> Bool { Bool() }

      extension <T> {Void, T} {
        fun f() {}
      }

      public fun f(x: inout Int64) auto -> Int64 {
        let   { (Int64(), ) }
        inout { Int64() }
      }

      fun g() {
        let x = Int()
        _ = x
        let f0 = fun[](a: Void) -> Void {
          let b = Int()
          _ = b
        }
      }

      """)

    // Exact match test cases.
    let expected: [String: (any Syntax.Type, String)] = [
      "W.X": (AssociatedTypeDeclaration.self, "M0.#.W.X"),
      "MyEnum.one": (EnumCaseDeclaration.self, "M0.#.MyEnum.one"),
      "MyEnum.two": (EnumCaseDeclaration.self, "M0.#.MyEnum.two"),
      "MyEnum": (EnumDeclaration.self, "M0.#.MyEnum"),
      "複雑(サ:シ:)": (
        FunctionDeclaration.self,
        "M0.#.fun 複雑: [Void]("
          + "サ: M0.#.B<Hylo.Int>, シ: M0.#.P<Hylo.Int, M0.#.P<Hylo.Bool, M0.#.B<Hylo.Int>>>"
          + ") let -> Hylo.Int"
      ),
      "複雑2(ス:_:)": (
        FunctionDeclaration.self,
        "M0.#.static fun 複雑2: [Void](ス: Hylo.Int, Hylo.Bool) let -> Hylo.Bool"
      ),
      "MyEnum.T": (GenericParameterDeclaration.self, "M0.#.MyEnum.T"),
      "B.X": (GenericParameterDeclaration.self, "M0.#.B.X"),
      "複雑(サ:シ:).a": (
        ParameterDeclaration.self,
        "M0.#.fun 複雑: [Void]("
          + "サ: M0.#.B<Hylo.Int>, "
          + "シ: M0.#.P<Hylo.Int, M0.#.P<Hylo.Bool, M0.#.B<Hylo.Int>>>"
          + ") let -> Hylo.Int.a"
      ),
      "B": (StructDeclaration.self, "M0.#.B"),
      "P": (StructDeclaration.self, "M0.#.P"),
      "W": (TraitDeclaration.self, "M0.#.W"),
      "B.x": (VariableDeclaration.self, "M0.#.B.x"),
      "P.x": (VariableDeclaration.self, "M0.#.P.x"),
      "P.y": (VariableDeclaration.self, "M0.#.P.y"),
      "g.x": (VariableDeclaration.self, "M0.#.fun g: [Void]() let -> Void.x"),
      "f.f@let": (
        VariantDeclaration.self,
        "M0.#.fun bundle f: bundle<[Void](Hylo.Int64) auto -> Hylo.Int64, [let, inout]>.let"
      ),
      "f.f@inout": (
        VariantDeclaration.self,
        "M0.#.fun bundle f: bundle<[Void](Hylo.Int64) auto -> Hylo.Int64, [let, inout]>.inout"
      ),
    ]

    // Substring match test cases.
    let expected2: [String: (any Syntax.Type, String)] = [
      ">.X": (
        TypeAliasDeclaration.self,
        "M0.#.given M0.#.W<Void> where .X"
      ),
      "B.x": (BindingDeclaration.self, "M0.#.B.[x]"),
      "$<ConformanceDeclaration at": (
        ConformanceDeclaration.self,
        "M0.#.given M0.#.W<Void> where "
      ),
      "$<ExtensionDeclaration at": (
        ExtensionDeclaration.self,
        "M0.#.extension <GenericParameterUser<...T>> {Void, GenericParameterUser<...T>} where "
      ),
      ">.b": (
        VariableDeclaration.self, "M0.#.fun g: [Void]() let -> Void.$anonymous.b"
      ),
    ]

    for (n, (t, r)) in expected {
      guard let d = p.findDeclaration(t, named: n, in: m0) else {
        XCTFail("unable to find declaration \(n)")
        continue
      }
      assertManglingOf(declaration: d, in: p, is: r)
    }
    for (n, (t, r)) in expected2 {
      guard let d = p.findDeclaration(t, in: m0, debugNameMatching: { $0.contains(n) }) else {
        XCTFail("unable to find declaration with name containing \(n)")
        continue
      }
      assertManglingOf(declaration: d, in: p, is: r)
    }

  }

  /// Tests that the demangling for a selection of declarations don't contain errors.
  func testDeclarationsSelection() async {
    let (p, m0) = await typeCheckedWithMinimalStandardLibrary(
      """
      public struct A {}

      trait X {}

      trait Indexable {
        type Index
        fun index(of: Self) -> Index
        fun size() -> Index

        given Indexable is X {}
      }

      struct MyInt {
        public memberwise init
        public fun infix+ (other: Self) -> Self { Self() }
      }
      struct MyInt64 {
        public memberwise init
        public fun infix+ (other: Self) -> Self { Self() }
      }
      type Number = MyInt

      struct Angle {
        public var radians: MyInt64
        public memberwise init
        public init(degrees: MyInt64) {
          &self.radians = MyInt64()
        }
      }

      struct B<X> {
        public memberwise init
      }

      struct P<X, Y> {
        public memberwise init
      }

      fun français(_ x: MyInt, label y: A) -> MyInt {
        let (bar, ham) = (MyInt(), MyInt())
        return bar + ham
      }

      fun 複雑(サ: B<MyInt>, シ: P<MyInt, P<Bool, B<MyInt>>>) -> MyInt { MyInt() }
      fun 複雑2(ス: MyInt, セ: Bool) -> Bool { Bool() }

      fun foo(y: MyInt) {
        let local = MyInt()
        let lambda = fun[let capture = local](x x: MyInt) { capture + x }
        if Bool() {
          let z = lambda(x: y)
          _ = z
        }

        struct U {
          fun hammer() {}
        }

        given Number is X {}
      }

      fun bar() {
        let f = fun (a: Int) -> Void {}
        let g = fun (a: Int) -> Void {}
      }
      """)

    for d in p[m0].topLevelDeclarations {
      assertDemanglingIsOk(mangled: p.mangled(d))
    }
  }

  /// Tests demangling for declarations with more generics.
  func testDeclarationsWithMoreGenerics() async {
    let (p, m0) = await typeCheckedWithMinimalStandardLibrary(
      """
      trait P { type X }

      given Void is P { type X = Void }

      fun check<T>(x: T) {}

      fun f0<T where T == Void>(x: T.X) {
        check<Void>(x)
      }

      fun f1<T, U where T == U, T is P>(x: U.X) {
        check<T.X>(x)
        let y: T.X = x
      }

      fun f2<T, U where T == U, T is P, U is P, T.X == U.X>(x: U.X) {
        check<T.X>(x)
        let y: T.X = x
      }
      """)

    for d in p[m0].topLevelDeclarations {
      assertDemanglingIsOk(mangled: p.mangled(d))
    }
  }

  /// Tests mangling and demangling in cases where entity lookup is used internally.
  func testReuseScopes() async {
    let (p, m0) = await typeCheckedWithMinimalStandardLibrary(
      """
      struct A {
        public memberwise init

        struct X {}
        struct Y {}
      }
      struct B {
        public memberwise init

        struct X {}
        struct Y {}

        fun f1(x: X, y: Y) {}
        fun f2(x: A.X, y: A.Y) {}
      }

      """)

    let expected: [String: (any Syntax.Type, String)] = [
      "A.X": (StructDeclaration.self, "M0.#.A.X"),
      "A.Y": (StructDeclaration.self, "M0.#.A.Y"),
      "B.X": (StructDeclaration.self, "M0.#.B.X"),
      "B.Y": (StructDeclaration.self, "M0.#.B.Y"),
      "B.f1(_:_:)": (
        FunctionDeclaration.self,
        "M0.#.B.fun f1: [Void](self: M0.#.B, M0.#.B.X, M0.#.B.Y) let -> Void"
      ),
      "B.f2(_:_:)": (
        FunctionDeclaration.self,
        "M0.#.B.fun f2: [Void](self: M0.#.B, M0.#.A.X, M0.#.A.Y) let -> Void"
      ),
    ]

    for (n, (t, r)) in expected {
      guard let d = p.findDeclaration(t, named: n, in: m0) else {
        XCTFail("unable to find declaration \(n)")
        continue
      }
      assertManglingOf(declaration: d, in: p, is: r)
    }
  }

  /// Tests the mangling and demangling of the names of IR functions.
  func testIRFunctionNames() async {
    var (p, m0) = await typeCheckedWithMinimalStandardLibrary(conformingProgram)

    let greet = p.findDeclaration(FunctionDeclaration.self, named: "Greeter.greet", in: m0)!
    let conformance = p.firstDeclaration(ConformanceDeclaration.self, in: m0)!
    let origin = p.firstDeclaration(BindingDeclaration.self, in: m0)!
    let robot = p.firstDeclaration(StructDeclaration.self, named: "Robot", in: m0)!

    // A synthetic witness constructor, which the compiler would not create: `Robot` isn't generic.
    let constructor = p.types.demand(
      UniversalType(
        parameters: [p.types.demand(GenericParameter.nth(0, .proper))],
        head: p.types.demand(Struct(declaration: robot)).erased))

    let names: [IRFunction.Name] = [
      .lowered(greet),
      .initializer(origin),
      .synthesized(greet, TypeArguments()),
      .implementation(greet, conformance, TypeArguments()),
      .typeWitnessConstructor(constructor),
      .existentialized(.lowered(greet)),
      .slide(.lowered(greet), 0),
      .plateau(.lowered(greet), 0),
      .applied(.lowered(greet), 0),
    ]

    XCTAssertEqual(
      Set(IRFunction.Name.Kind.allCases).subtracting(names.map(\.kind)), [],
      "these cases of IRFunction.Name are not covered by this test")

    for n in names {
      assertDemanglingIsOk(mangled: p.mangled(n), of: "IRFunction.Name.\(n.kind)")
    }
  }

  /// Tests that the initializers of bindings declaring the same names in different modules are
  /// mangled differently.
  func testInitializerNamesAreQualified() async {
    var p = await Program.withMinimalStandardLibrary()
    let m0 = p.addUserModule(named: "M0", source: "let origin = Int()")
    let m1 = p.addUserModule(named: "M1", source: "let origin = Int()")

    p = await p.typeChecked()
    failIfContainsError(p)

    let mangled = [m0, m1].map { (m) in
      let origin = p.firstDeclaration(BindingDeclaration.self, in: m)!
      return p.mangled(.initializer(origin))
    }
    XCTAssertNotEqual(mangled[0], mangled[1])

    for (m, s) in zip(["M0", "M1"], mangled) {
      assertDemanglingIsOk(mangled: s, of: "initializer in \(m)")
      let demangled = DemangledSymbol(s).description
      XCTAssert(demangled.hasPrefix("init \(m)."), "(demangled: \(demangled))")
    }
  }

  /// Tests the mangling and demangling of the names of IR globals.
  func testIRGlobalNames() async {
    let (p, m0) = await typeCheckedWithMinimalStandardLibrary(conformingProgram)

    let robot = p.firstDeclaration(StructDeclaration.self, named: "Robot", in: m0)!
    let origin = p.firstDeclaration(BindingDeclaration.self, in: m0)!

    let names: [IRGlobal.Name] = [
      .lowered(origin),
      .witness(p.type(assignedTo: robot)),
    ]

    XCTAssertEqual(
      Set(IRGlobal.Name.Kind.allCases).subtracting(names.map(\.kind)), [],
      "these cases of IRGlobal.Name are not covered by this test")

    for n in names {
      assertDemanglingIsOk(mangled: p.mangled(n), of: "IRGlobal.Name.\(n.kind)")
    }
  }

  /// A program declaring a struct, a trait, a conformance of the former to the latter, and a
  /// global binding.
  private var conformingProgram: SourceFile {
    """
    struct Robot { public memberwise init }
    trait Greeter { fun greet() }
    given Robot is Greeter { fun greet() {} }
    let origin = Robot()
    """
  }

  /// Tests the mangling and demangling of reserved types in `program`.
  private func testReservedTypesMangling(program: inout Program) {
    assertManglingOf(type: .never, in: program, is: "Never")
    assertManglingOf(type: .void, in: program, is: "Void")
  }

  /// Tests the mangling and demangling of core types in `program`.
  private func testCoreTypesMangling(program: inout Program) {
    assertManglingOf(type: program.standardLibraryType(.bool), in: program, is: "Hylo.Bool")
    assertManglingOf(type: program.standardLibraryType(.int), in: program, is: "Hylo.Int")
    assertManglingOf(type: program.standardLibraryType(.int64), in: program, is: "Hylo.Int64")
  }

  /// Tests the mangling and demangling of arrow types in `program`.
  private func testArrowTypeMangling(program: inout Program) {
    let int = program.standardLibraryType(.int)
    let int64 = program.standardLibraryType(.int64)
    let bool = program.standardLibraryType(.bool)

    let arrow = Arrow(
      effect: .inout,
      environment: int64,
      inputs: [
        .init(label: "x", access: .let, type: int),
        .init(label: "y", access: .sink, type: int64),
      ],
      output: bool)

    assertManglingOf(
      type: program.types.demand(arrow).erased, in: program,
      is: "[Hylo.Int64](x: Hylo.Int, y: Hylo.Int64) inout -> Hylo.Bool")
  }

  /// Tests the mangling and demangling of associated types in `program`.
  private func testAssociatedTypeMangling(module m: Module.ID, program: inout Program) {
    let provider = program.firstTopLevelDeclaration(named: "Provider", in: m)!
    let traitDeclaration = TraitDeclaration.ID(uncheckedFrom: provider.erased)
    let providerRequirement = program.types.demand(Trait(declaration: traitDeclaration))
    let providerType = providerRequirement.erased
    let providerSelf = program.types.demand(GenericParameter.conformer(traitDeclaration, .proper))
    let providerWitness = WitnessExpression(
      value: .abstract,
      type: program.types.demand(
        TypeApplication(abstraction: providerType, arguments: [providerSelf: providerSelf.erased])
      ).erased)
    let output = program.requirements(of: providerRequirement).types.first!

    assertManglingOf(
      type: program.types.demand(
        AssociatedType(
          declaration: output,
          qualification: providerWitness)).erased, in: program,
      is: "M0.#.Provider.Output.M0.#.Provider<GenericParameterConformer<M0.#.Provider>>")
  }

  /// Tests the mangling and demangling of enum types in `program`.
  private func testEnumTypeMangling(module m: Module.ID, program: inout Program) {
    let d = program.firstTopLevelDeclaration(named: "MyEnum", in: m)!
    assertManglingOf(
      type: program.types.demand(
        Enum(declaration: .init(uncheckedFrom: d.erased))).erased, in: program,
      is: "M0.#.MyEnum")
  }

  /// Tests the mangling and demangling of equality witness types in `program`.
  private func testEqualityWitnessMangling(program: inout Program) {
    let int = program.standardLibraryType(.int)
    let int64 = program.standardLibraryType(.int64)
    let t = EqualityWitness(lhs: int.erased, rhs: int64.erased)
    assertManglingOf(
      type: program.types.demand(t).erased, in: program, is: "Hylo.Int == Hylo.Int64")
  }

  /// Tests the mangling and demangling of function pointer types in `program`.
  private func testFunctionPointerMangling(program: inout Program) {
    let int = program.standardLibraryType(.int)
    let int64 = program.standardLibraryType(.int64)
    let bool = program.standardLibraryType(.bool)
    let arrow = program.types.demand(
      Arrow(
        effect: .inout,
        environment: int64,
        inputs: [
          .init(label: "x", access: .set, type: int),
          .init(label: "y", access: .inout, type: int64),
        ],
        output: bool))
    let t = program.types.pointer(to: arrow).erased
    assertManglingOf(
      type: t, in: program, is: "ptr (Hylo.Int64, Hylo.Int, Hylo.Int64) -> Hylo.Bool")
  }

  /// Tests the mangling and demangling of generic parameter types in `program`.
  private func testGenericParameterMangling(module m: Module.ID, program: inout Program) {
    let provider = Array(program.collectTopLevel(TraitDeclaration.self, of: m)).first!
    assertManglingOf(
      type: program.types.demand(GenericParameter.conformer(provider, .proper)).erased,
      in: program,
      is: "GenericParameterConformer<M0.#.Provider>")

    let myEnum = Array(program.collectTopLevel(EnumDeclaration.self, of: m)).first!
    let userParameter = program[myEnum].parameters.first!
    assertManglingOf(
      type: program.types.demand(GenericParameter.user(userParameter, .proper)).erased,
      in: program,
      is: "GenericParameterUser<M0.#.MyEnum.T>")

    assertManglingOf(
      type: program.types.demand(GenericParameter.nth(3, .proper)).erased,
      in: program,
      is: "GenericParameterNth<3>")
  }

  /// Tests the mangling and demangling of implication types in `program`.
  private func testImplicationTypeMangling(program: inout Program) {
    let bool = program.standardLibraryType(.bool)
    let int = program.standardLibraryType(.int)
    let int64 = program.standardLibraryType(.int64)
    let t = Implication(context: [bool.erased, int.erased], head: int64.erased)
    assertManglingOf(
      type: program.types.demand(t).erased, in: program, is: "(Hylo.Bool, Hylo.Int) => Hylo.Int64")
  }

  /// Tests the mangling and demangling of literal types in `program`.
  private func testLiteralTypeMangling(program: inout Program) {
    assertManglingOf(
      type: program.types.demand(LiteralType.integer).erased,
      in: program,
      is: "IntegerLiteral")
    assertManglingOf(
      type: program.types.demand(LiteralType.float).erased,
      in: program,
      is: "FloatLiteral")
  }

  /// Tests the mangling and demangling of machine types in `program`.
  private func testMachineTypeMangling(program: inout Program) {
    let expected: [(MachineType, String)] = [
      (MachineType.i(8), "i8"),
      (MachineType.i(16), "i16"),
      (MachineType.i(32), "i32"),
      (MachineType.i(64), "i64"),
      (MachineType.word, "word"),
      (MachineType.float16, "float16"),
      (MachineType.float32, "float32"),
      (MachineType.float64, "float64"),
      (MachineType.float128, "float128"),
      (MachineType.ptr, "ptr"),
    ]

    for (type, mangling) in expected {
      assertManglingOf(type: program.types.demand(type).erased, in: program, is: mangling)
    }
  }

  /// Tests the mangling and demangling of metakind types in `program`.
  private func testMetakindTypeMangling(program: inout Program) {
    assertManglingOf(
      type: program.types.demand(Metakind(inhabitant: .proper)).erased,
      in: program,
      is: "Metakind<*>")
  }

  /// Tests the mangling and demangling of opaque environment types in `program`.
  private func testOpaqueEnvironmentTypeMangling(module m: Module.ID, program: inout Program) {
    let d = program.firstTopLevelDeclaration(named: "MyEnum", in: m)!
    let t = OpaqueType.environment(d)
    assertManglingOf(type: program.types.demand(t).erased, in: program, is: "some M0.#.MyEnum")
  }

  /// Tests the mangling and demangling of opaque environment types in `program`.
  private func testOpaquePayloadTypeMangling(module m: Module.ID, program: inout Program) {
    let d = program.firstTopLevelDeclaration(named: "MyEnum", in: m)!
    let t = OpaqueType.payload(program.castUnchecked(d, to: EnumDeclaration.self))
    assertManglingOf(type: program.types.demand(t).erased, in: program, is: "some M0.#.MyEnum")
  }

  /// Tests the mangling and demangling of remote types in `program`.
  private func testRemoteTypeMangling(program: inout Program) {
    let int = program.standardLibraryType(.int)
    let t = RemoteType(projectee: int.erased, access: .inout)
    assertManglingOf(type: program.types.demand(t).erased, in: program, is: "inout Hylo.Int")
  }

  /// Tests the mangling and demangling of struct types in `program`.
  private func testStructTypeMangling(module m: Module.ID, program: inout Program) {
    let d = program.firstTopLevelDeclaration(named: "A", in: m)!
    let t = Struct(declaration: .init(uncheckedFrom: d.erased))
    assertManglingOf(type: program.types.demand(t).erased, in: program, is: "M0.#.A")
  }

  /// Tests the mangling and demangling of trait types in `program`.
  private func testTraitTypeMangling(module m: Module.ID, program: inout Program) {
    let d = program.firstTopLevelDeclaration(named: "Provider", in: m)!
    let t = Trait(declaration: .init(uncheckedFrom: d.erased))
    assertManglingOf(type: program.types.demand(t).erased, in: program, is: "M0.#.Provider")
  }

  /// Tests the mangling and demangling of tuple types in `program`.
  private func testTupleTypeMangling(program: inout Program) {
    let bool = program.standardLibraryType(.bool)
    let int = program.standardLibraryType(.int)

    let t2 = program.types.demand(Tuple([bool.erased, .void]))
    assertManglingOf(type: t2.erased, in: program, is: "{Hylo.Bool, Void}")

    let t3 = program.types.demand(Tuple([bool.erased, int.erased, .void]))
    assertManglingOf(type: t3.erased, in: program, is: "{Hylo.Bool, Hylo.Int, Void}")

    // Homogeneous tuples are represented as buffers, possibly nested in or containing products.
    let b3 = Tuple(repeating: int.erased, count: 3)
    let buffers: [(Tuple, String)] = [
      (Tuple([bool.erased]), "Hylo.Bool[1]"),
      (b3, "Hylo.Int[3]"),
      (Tuple([program.types.demand(b3).erased, bool.erased]), "{Hylo.Int[3], Hylo.Bool}"),
      (Tuple(repeating: t2.erased, count: 10_000), "{Hylo.Bool, Void}[10000]"),
    ]
    for (t, expected) in buffers {
      assertManglingOf(type: program.types.demand(t).erased, in: program, is: expected)
    }

    // The element of a buffer is mangled once, regardless of the buffer's size.
    let pair = program.types.demand(Tuple(repeating: t2.erased, count: 2))
    let many = program.types.demand(buffers.last!.0)
    let (small, large) = (program.mangled(pair), program.mangled(many))
    XCTAssertLessThanOrEqual(large.count - small.count, 4, "\(small) vs. \(large)")
  }

  /// Tests the mangling and demangling of type application types in `program`.
  private func testTypeApplicationMangling(module m: Module.ID, program: inout Program) {
    let int = program.standardLibraryType(.int)
    let myEnum = Array(program.collectTopLevel(EnumDeclaration.self, of: m)).first!
    let enumParameter = program[myEnum].parameters.first!
    let formal = program.types.demand(GenericParameter.user(enumParameter, .proper))
    let abstraction = program.types.demand(Enum(declaration: myEnum)).erased
    let t = TypeApplication(abstraction: abstraction, arguments: [formal: int.erased])
    assertManglingOf(
      type: program.types.demand(t).erased,
      in: program,
      is: "M0.#.MyEnum<Hylo.Int>")
  }

  /// Tests the mangling and demangling of universal types in `program`.
  private func testUniversalTypeMangling(program: inout Program) {
    let parameter = program.types.demand(GenericParameter.nth(1, .proper))
    let t = UniversalType(parameters: [parameter], head: parameter.erased)
    assertManglingOf(
      type: program.types.demand(t).erased,
      in: program,
      is: "<GenericParameterNth<1>> GenericParameterNth<1>")
  }

  /// Tests the mangling and demangling of type alias types in `program`.
  private func testTypeAliasMangling(module m: Module.ID, program: inout Program) {
    let c = program.firstTopLevelDeclaration(named: "C", in: m)!
    let output = (program[c] as! StructDeclaration).members[0]
    assertManglingOf(
      type: program.type(assignedTo: output),
      in: program,
      is: "Metatype<typealias M0.#.C.Output = Hylo.Int>")
  }

  /// Asserts that the mangling of `t` in `p` equals `expected`.
  private func assertManglingOf(type t: AnyTypeIdentity, in p: Program, is expected: String) {
    let m = p.mangled(t)
    let demangled = DemangledSymbol(m).description
    XCTAssertEqual(
      demangled, expected,
      "demangling of type \(t) is incorrect (mangled: \(m))"
    )
  }

  /// Asserts that the mangling of `d` in `p` equals `expected`.
  private func assertManglingOf(
    declaration d: DeclarationIdentity, in p: Program, is expected: String
  ) {
    let m = p.mangled(d)
    let demangled = DemangledSymbol(m).description
    XCTAssertEqual(
      demangled, expected,
      "demangling of declaration \(d) is incorrect (mangled: \(m))"
    )
  }

}

extension IRFunction.Name {

  /// A case of `IRFunction.Name`.
  internal enum Kind: CaseIterable {

    case lowered, initializer, synthesized, implementation, typeWitnessConstructor
    case existentialized, slide, plateau, applied

  }

  /// The case of `self`.
  ///
  /// Ensures exhaustive testing.
  internal var kind: Kind {
    switch self {
    case .lowered: .lowered
    case .initializer: .initializer
    case .synthesized: .synthesized
    case .implementation: .implementation
    case .typeWitnessConstructor: .typeWitnessConstructor
    case .existentialized: .existentialized
    case .slide: .slide
    case .plateau: .plateau
    case .applied: .applied
    }
  }

}

extension IRGlobal.Name {

  /// A case of `IRGlobal.Name`.
  internal enum Kind: CaseIterable {

    case lowered, witness

  }

  /// The case of `self`.
  ///
  /// Ensures exhaustive testing.
  internal var kind: Kind {
    switch self {
    case .lowered: .lowered
    case .witness: .witness
    }
  }

}
