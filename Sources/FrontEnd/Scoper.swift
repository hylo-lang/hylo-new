import OrderedCollections
import Utilities

/// A function computing the scoping relationships of a module.
public struct Scoper {

  /// Creates an instance.
  public init() {}

  /// Computes the scoping relationships in `m`, which is in `p`.
  public func visit(_ m: Module.ID, of p: inout Program) async {
    let ts = p[m].sources.values.indices.map { (i) in
      Task.detached { [p] in
        let f = SourceFile.ID(module: m, offset: i)
        var v = Visitor(p[f])
        for n in p[f].roots {
          p.visit(n, calling: &v)
        }
        return v
      }
    }

    for (i, t) in ts.enumerated() {
      let f = SourceFile.ID(module: m, offset: i)
      var v = await t.value
      modify(&p[f]) { (w) in
        swap(&w.topLevelDeclarations, &v.topLevelDeclarations)
        swap(&w.syntaxToParent, &v.syntaxToParent)
        swap(&w.scopeToDeclarations, &v.scopeToDeclarations)
        swap(&w.variableToBinding, &v.variableToBinding)
      }
      assert(p[f].syntax.count == v.syntaxToParent.count)
    }
  }

  /// The computation of the scoping relationships in a single source file.
  private struct Visitor: SyntaxVisitor, Sendable {

    /// The top-level declarations in the file.
    var topLevelDeclarations: [DeclarationIdentity]

    /// A table from syntax tree to the scope that contains it.
    var syntaxToParent: [Int]

    /// A table from scope to the declarations that it contains directly.
    var scopeToDeclarations: [Int: [DeclarationIdentity]]

    /// A table from variable declaration to its containing binding declaration, if any.
    var variableToBinding: [Int: BindingDeclaration.ID]

    /// The innermost lexical scope currently visited.
    var innermostScope: Int

    /// The enclosing binding, present within the children of a binding's pattern.
    var enclosingBinding: BindingDeclaration.ID?

    /// Creates an instance for computing the relationships of `f`.
    init(_ f: Module.SourceContainer) {
      self.topLevelDeclarations = []
      self.syntaxToParent = f.syntaxToParent
      self.scopeToDeclarations = [:]
      self.variableToBinding = [:]
      self.innermostScope = -1
      self.enclosingBinding = nil
    }

    mutating func willEnter(_ n: AnySyntaxIdentity, in program: Program) -> Bool {
      syntaxToParent[n.offset] = innermostScope

      // Conditional expression require special handling.
      if let e = program.cast(n, to: If.self) {
        // The conditions and success branch are in the scope of the expression.
        innermostScope = n.offset
        scopeToDeclarations[innermostScope] = []
        program.visit(program[e].conditions, calling: &self)
        program.visit(program[e].success, calling: &self)

        // The failure branch is in the scope of the expression's parent.
        innermostScope = syntaxToParent[e.offset]
        program.visit(program[e].failure, calling: &self)
        return false
      }

      if program.tag(of: n) == VariableDeclaration.self {
        variableToBinding[n.offset] = enclosingBinding
      }

      if let m = program.castToDeclaration(n) {
        if innermostScope >= 0 {
          scopeToDeclarations[innermostScope]!.append(m)
        } else {
          topLevelDeclarations.append(m)
        }
      }

      if program.isScope(n) {
        innermostScope = n.offset
        scopeToDeclarations[innermostScope] = []
      }

      // Binding declarations only own variables declared in their pattern, not their initializer.
      if let b = program.cast(n, to: BindingDeclaration.self) {
        enclosingBinding = b
        program.visit(program[b].pattern, calling: &self)
        enclosingBinding = nil

        program.visit(program[b].initializer, calling: &self)
        return false
      }

      return true
    }

    mutating func willExit(_ n: AnySyntaxIdentity, in program: Program) {
      if program.isScope(n) {
        innermostScope = syntaxToParent[n.offset]
      }
    }

  }

}
