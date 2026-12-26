@testable import FrontEnd

extension Program {

  /// Finds the first top-level declaration of `m` having debug name `n`, returning its identity,
  /// or `nil` if no such declaration exists.
  func firstTopLevelDeclaration(named n: String, in m: Module.ID) -> DeclarationIdentity? {
    self[m].topLevelDeclarations.first { (d) in debugName(of: d) == n }
  }

  /// Finds the first declaration of `m` of type `t` having debug name `n`, returning its
  /// identity, or `nil` if no such declaration exists.
  func findDeclaration(
    _ t: any Syntax.Type, named n: String, in m: Module.ID
  ) -> DeclarationIdentity? {
    findDeclaration(t, in: m) { $0 == n }
  }

  /// Finds the first declaration of `m` of type `t` whose debug name satisfies `p`, returning its
  /// identity, or `nil` if no such declaration exists.
  func findDeclaration(
    _ t: any Syntax.Type, in m: Module.ID,
    debugNameMatching p: @escaping (String) -> Bool = { _ in true }
  ) -> DeclarationIdentity? {
    let hasMatchingName = SyntaxFilter.satisfies { (n) in
      p(debugName(of: DeclarationIdentity(uncheckedFrom: n)))
    }
    return select(from: m, .and(.tag(t), hasMatchingName))
      .first.map(DeclarationIdentity.init(uncheckedFrom:))
  }

  /// Finds the first declaration of `m` of type `t` having debug name `n`, returning its
  /// identity, or `nil` if no such declaration exists.
  func firstDeclaration<T: Declaration>(
    _ t: T.Type, named n: String, in m: Module.ID
  ) -> T.ID? {
    firstDeclaration(t, in: m) { $0 == n }
  }

  /// Finds the first declaration of `m` of type `t` whose debug name satisfies `p`, returning its
  /// identity, or `nil` if no such declaration exists.
  func firstDeclaration<T: Declaration>(
    _ t: T.Type, in m: Module.ID, debugNameMatching p: @escaping (String) -> Bool = { _ in true }
  ) -> T.ID? {
    findDeclaration(t, in: m, debugNameMatching: p).map({ (d) in T.ID(uncheckedFrom: d.erased) })
  }

}
