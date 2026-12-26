// Import FoundationEssentials instead of Foundation where possible, to save binary size.
#if canImport(FoundationEssentials)
  @_exported import FoundationEssentials
#else
  @_exported import Foundation
#endif
