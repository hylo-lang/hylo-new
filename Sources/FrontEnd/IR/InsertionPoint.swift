import StableCollections

/// Where an instruction should be inserted in a basic block.
internal enum InsertionPoint {

  /// Before another instruction.
  case before(AnyInstructionIdentity)

  /// The end of a basic block.
  case end(of: IRBlock.ID)

  /// Returns the insertion at the start of `b`, which is in `f`.
  static func start(of b: IRBlock.ID, in f: IRFunction) -> InsertionPoint {
    if let i = f.blocks[b].first {
      return .before(i)
    } else {
      return .end(of: b)
    }
  }

}

extension IRFunction {

  /// Returns the basic block into which instructions inserted at `p` are added.
  ///
  /// - Requires: `p` is a position in `self`.
  internal func block(containing p: InsertionPoint) -> IRBlock.ID {
    switch p {
    case .before(let i):
      return self.block(defining: i)
    case .end(let b):
      return b
    }
  }

}
