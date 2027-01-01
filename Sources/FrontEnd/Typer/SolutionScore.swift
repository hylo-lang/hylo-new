/// A value measuring the correctness of a solution.
internal struct SolutionScore {

  /// The raw value of the score.
  private var rawValue: UInt64

  /// Creates an instance with the given raw value.
  private init(rawValue: UInt64) {
    self.rawValue = rawValue
  }

  /// Creates an instance with the given properties.
  internal init(errors: Int, penalties: Int) {
    assert(errors < UInt32.max && penalties < UInt32.max)
    self.rawValue = UInt64(errors) << 32 | UInt64(penalties)
  }

  /// The number of unsatisfiable root goals.
  internal var errors: Int {
    get { Int(truncatingIfNeeded: rawValue >> 32) }
    set { self.rawValue = UInt64(newValue) << 32 | UInt64(penalties) }
  }

  /// The number of penalties associated with the solution.
  internal var penalties: Int {
    get { Int(truncatingIfNeeded: rawValue & ((1 << 32) - 1)) }
    set { self.rawValue = UInt64(errors) << 32 | UInt64(newValue) }
  }

  /// The best possible score.
  internal static let zero = SolutionScore(rawValue: 0)

  /// The worst possible score.
  internal static let worst = SolutionScore(rawValue: .max)

}

extension SolutionScore: Comparable {

  internal static func < (l: Self, r: Self) -> Bool {
    l.rawValue < r.rawValue
  }

}
