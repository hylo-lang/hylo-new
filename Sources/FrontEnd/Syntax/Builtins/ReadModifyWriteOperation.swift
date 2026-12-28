import Archivist

/// An atomic operation that reads a memory location and writes a new value to it.
@Archivable
public enum ReadModifyWriteOperation: String, Hashable, Sendable, CaseIterable {

  /// Swaps two values.
  case xchg

  /// Increments the value in memory.
  case add

  /// Decrements the value in memory.
  case sub

  /// Writes the result of a bitwise AND to memory.
  case and

  /// Writes the inversed result of a bitwise AND to memory.
  case nand

  /// Writes the result of a bitwise OR to memory.
  case or

  /// Writes the result of a Bitwise XOR to memory.
  case xor

  /// Writes the largest of two values to memory, using signed comparison.
  case max

  /// Writes the smallest of two values to memory, using signed comparison.
  case min

  /// Writes the largest of two values to memory, using unsigned comparison.
  case umax

  /// Writes the smallest of two values to memory, using unsigned comparison.
  case umin

  /// Increments the value in memory, using gloating-point arithmetic.
  case fadd

  /// Decrements the value in memory, using gloating-point arithmetic.
  case fsub

  /// Writes the largest of two values to memory, using floating-pointer comparison.
  case fmax

  /// Writes the smallest of two values to memory, using unsigned comparison.
  case fmin

  /// Increments the value with wraparound to zero when the result is above the operand.
  case uincwrap

  /// Decements the value with wraparound to the operand when the result is below 0.
  case udecwrap

  /// Subtracts the operand from the value iff the operation does not cause unsigned overflow.
  case usubcond

  /// Subtracts the operand from the value with unsigned clamping to zero.
  case usubsat


}
