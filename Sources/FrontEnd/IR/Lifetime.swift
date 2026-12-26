import Utilities

/// A region of the program rooted at a definition.
///
/// A lifetime rooted at a definition `d` is a region starting immediately after `d` and covering
/// a set of uses dominated by `d`. It is represented by a table mapping each basic block in which
/// the definition is used to a pair of flags (`in`, `out`), where `in` is set iff `d` is live at
/// the entry of the block, in which case we say the operand is *live-in*, and `out` is set iff `d`
/// is live at the exit of the block, in which case we say that the operand is *live-out*.
///
/// The operand may not be live-in for all successors of a block in which it is live-out. This
/// situation arises when a definition is used in only a subset of a block's predecessors.
///
/// - Note: The definition of an operand `o` isn't part of `o`'s lifetime.
internal struct Lifetime: Sendable {

  internal typealias Coverage = SortedDictionary<IRBlock.ID, BlockCoverage>

  /// A position before or after an instruction.
  internal enum Boundary {

    /// The position immediately before the first instruction of a basic block.
    case start(of: IRBlock.ID)

    /// The position immediately before an instruction.
    case before(AnyInstructionIdentity)

    /// The position immediately after an instruction.
    case after(AnyInstructionIdentity)

  }

  /// A data structure encoding how a block covers the lifetime.
  internal enum BlockCoverage: Sendable {

    /// The operand is live-in and live-out.
    case liveInAndOut

    /// The operand is only live-out.
    case liveOut

    /// The operand is only live-in. The payload is its last use.
    case liveIn(lastUse: Use)

    /// The operand is neither live-in or live-out, but it's used in the block.
    ///
    /// The payload is its last use, unless the block only contains a definition with no use. In
    /// that case, the playload is `nil`.
    case closed(lastUse: Use?)

  }

  /// The operand whose `self` is the lifetime.
  ///
  /// - Note: `operand` is either an instruction or a basic block parameter.
  internal let operand: IRValue

  /// The set of instructions in the lifetime.
  internal private(set) var coverage: Coverage

  /// Creates an empty lifetime.
  internal init(operand: IRValue) {
    self.operand = operand
    self.coverage = [:]
  }

  /// Creates an instance with the given properties.
  internal init(operand: IRValue, coverage: Coverage) {
    self.operand = operand
    self.coverage = coverage
  }

  /// `true` iff the lifetime is empty.
  internal var isEmpty: Bool {
    for blockCoverage in coverage.values {
      switch blockCoverage {
      case .liveInAndOut, .liveOut, .liveIn, .closed(lastUse: .some):
        return false
      default:
        continue
      }
    }
    return true
  }

  /// Extends `self` to define how `b` is covered.
  ///
  /// - Requires: `b` is not assigned any coverage.
  internal mutating func defineCoverage(_ c: BlockCoverage, for b: IRBlock.ID) {
    assert(coverage[b] == nil)
    coverage[b] = c
  }

}
