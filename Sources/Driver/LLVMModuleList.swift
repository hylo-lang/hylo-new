import FrontEnd
import SwiftyLLVM

/// A collection of Hylo modules compiled to LLVM.
internal struct Modules: ~Copyable {

  /// A compiled module and its identity.
  private struct Slot: ~Copyable {

    /// The identity of the compiled module.
    let identity: FrontEnd.Module.ID

    /// The LLVM representation of the module.
    var contents: SwiftyLLVM.Module

    /// A pointer to the next element in the collection, if any.
    var next: UnsafeMutablePointer<Slot>?

  }

  /// A pointer to the first element in the collection.
  private var head: UnsafeMutablePointer<Slot>?

  /// Creates an empty collection.
  internal init() {
    self.head = nil
  }

  deinit {
    var cursor = head
    while let slot = cursor {
      cursor = slot.pointee.next
      slot.deinitialize(count: 1)
      slot.deallocate()
    }
  }

  /// Returns `true` iff `identity` is assigned in `self`.
  internal func contains(_ identity: FrontEnd.Module.ID) -> Bool {
    slot(for: identity) != nil
  }

  /// Assigns `contents` to `identity`.
  internal mutating func assign(
    _ contents: consuming SwiftyLLVM.Module, for identity: FrontEnd.Module.ID
  ) {
    if let s = slot(for: identity) {
      swap(&contents, &s.pointee.contents)
    } else {
      let next = UnsafeMutablePointer<Slot>.allocate(capacity: 1)
      next.initialize(to: .init(identity: identity, contents: contents, next: head))
      head = next
    }
  }

  /// Returns the result of `action` applied with the contents of the module with `identity`.
  ///
  /// - Requires: `identity` is assigned in `self`.
  internal func withContents<R>(
    for identity: FrontEnd.Module.ID, _ action: (borrowing SwiftyLLVM.Module) throws -> R
  ) rethrows -> R {
    try action(slot(for: identity)!.pointee.contents)
  }

  /// Returns a pointer to the slot assigning `identity` in `self`, if any.
  private func slot(for identity: FrontEnd.Module.ID) -> UnsafeMutablePointer<Slot>? {
    var cursor = head
    while let slot = cursor {
      if slot.pointee.identity == identity {
        return slot
      } else {
        cursor = slot.pointee.next
      }
    }
    return nil
  }

}
