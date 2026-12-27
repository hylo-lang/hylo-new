import Archivist

/// The memory ordering semantics of an atomic operation.
@Archivable
public enum AtomicOrdering: String, Hashable, Sendable, CaseIterable {

  /// No ordering constraints imposed on other reads or writes.
  case relaxed

  /// Requires that no read or write can be reordered on the memory that this load accesses.
  case acquire

  /// Requires that no read or write can be reordered on the memory that this store accesses.
  case release

  /// Requires that no read or write can be reordered on the memory that this operation accesses.
  case acqrel

  /// Requires the same constraints as `.acquireRelease` and additionally that this and all other
  /// sequentially consistent operations are executed in a total sequential order.
  case seqcst

  /// `true` iff `self` describes the ordering semantics of a load.
  public var isLoad: Bool {
    switch self {
    case .relaxed, .acquire, .seqcst:
      return true
    default:
      return false
    }
  }

  /// `true` iff `self` describes the ordering semantics of a store.
  public var isStore: Bool {
    switch self {
    case .relaxed, .release, .seqcst:
      return true
    default:
      return false
    }
  }

  /// `true` iff `self` describes the ordering semantics of a fence.
  public var isFence: Bool {
    switch self {
    case .acquire, .release, .acqrel, .seqcst:
      return true
    default:
      return false
    }
  }

}
