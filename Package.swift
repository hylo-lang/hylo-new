// swift-tools-version:6.3
import PackageDescription

#if os(Windows)
  let onWindows = true
#else
  let onWindows = false
#endif

/// Settings common to all Swift targets.
let commonSwiftSettings: [SwiftSetting] = [
  .unsafeFlags(["-warnings-as-errors"]),
  .enableUpcomingFeature("MemberImportVisibility"),
]

let package = Package(
  name: "Hylo",
  platforms: [
    .macOS(.v26)
  ],
  products: [
    .executable(name: "hc", targets: ["hc"]),
    .executable(name: "hylo-demangle", targets: ["hylo-demangle"]),
    .library(name: "HyloStandardLibrary", targets: ["StandardLibrary"]),
    .library(name: "HyloFrontEnd", targets: ["FrontEnd"]),
  ],
  dependencies: [
    // A fork depending on FoundationEssentials rather than all of Foundation, until
    // https://github.com/attaswift/BigInt/pull/144 is released.
    .package(
      url: "https://github.com/hylo-lang/BigInt.git",
      revision: "ddf7f7e9680a8db0a039467a4ff9d88686b263cf"),
    .package(
      url: "https://github.com/kyouko-taiga/Archivist.git",
      revision: "95a0ebdd1869041434a398ec9b7ce1f9e590c522"),
    .package(
      url: "https://github.com/apple/swift-algorithms.git",
      from: "1.2.0"),
    .package(
      url: "https://github.com/apple/swift-argument-parser.git",
      from: "1.7.0"),
    .package(
      url: "https://github.com/apple/swift-collections.git",
      from: "1.1.0"),
    .package(path: "./Swifty-LLVM"),
    .package(
      url: "https://github.com/swiftlang/swift-subprocess.git",
      from: "1.0.0"),
  ],
  targets: [
    .executableTarget(
      name: "hc",
      dependencies: [
        .target(name: "Driver"),
        .target(name: "FrontEnd"),
        .target(name: "HostUtilities"),
        .target(name: "Utilities"),
        .product(name: "ArgumentParser", package: "swift-argument-parser"),
        .product(name: "SwiftyLLVM", package: "Swifty-LLVM"),
      ],
      swiftSettings: commonSwiftSettings),

    .executableTarget(
      name: "hc-tests",
      dependencies: [
        .product(name: "ArgumentParser", package: "swift-argument-parser")
      ],
      swiftSettings: commonSwiftSettings),

    .executableTarget(
      name: "hylo-demangle",
      dependencies: [
        .target(name: "FrontEnd"),
        .product(name: "ArgumentParser", package: "swift-argument-parser"),
      ],
      swiftSettings: commonSwiftSettings),

    .executableTarget(
      name: "frontend-smoke-test",
      dependencies: [
        .target(name: "FoundationShim"),
        .target(name: "FrontEnd"),
        .target(name: "Utilities"),
      ],
      swiftSettings: commonSwiftSettings,
      linkerSettings: [
        // Increase the stack size for WASM builds (necessary for debug builds).
        .unsafeFlags(
          ["-Xlinker", "-z", "-Xlinker", "stack-size=8388608"],
          .when(platforms: [.wasi]))
      ]),

    .executableTarget(
      name: "hc-generate-stdlib",
      dependencies: [
        .product(name: "ArgumentParser", package: "swift-argument-parser"),
        .target(name: "HostUtilities"),
        .target(name: "Utilities"),
      ],
      swiftSettings: commonSwiftSettings),

    .target(
      name: "Driver",
      dependencies: [
        .target(name: "BackEnd"),
        .target(name: "FrontEnd"),
        .target(name: "HostUtilities"),
        .target(name: "StandardLibrary"),
        .target(name: "Utilities"),
        .product(name: "Archivist", package: "archivist"),
        .product(name: "Subprocess", package: "swift-subprocess"),
        .product(name: "SwiftyLLVM", package: "Swifty-LLVM"),
      ],
      swiftSettings: commonSwiftSettings),

    .target(
      name: "BackEnd",
      dependencies: [
        .target(name: "FrontEnd"),
        .target(name: "Utilities"),
        .product(name: "SwiftyLLVM", package: "Swifty-LLVM"),
      ],
      swiftSettings: commonSwiftSettings,
    ),

    .target(
      name: "FrontEnd",
      dependencies: [
        .target(name: "FoundationShim"),
        .target(name: "Utilities"),
        .target(name: "StableCollections"),
        .product(name: "Archivist", package: "archivist"),
        .product(name: "Algorithms", package: "swift-algorithms"),
        .product(name: "Collections", package: "swift-collections"),
        .product(name: "BigInt", package: "BigInt"),
      ],
      swiftSettings: commonSwiftSettings),

    .target(
      name: "StableCollections",
      dependencies: [
        .target(name: "Utilities")
      ],
      swiftSettings: commonSwiftSettings),

    .target(
      name: "StandardLibrary",
      path: "StandardLibrary",
      resources: [.copy("Sources")],
      swiftSettings: commonSwiftSettings,
      plugins: ["GenerateStandardLibraryPlugin"]),

    .target(
      name: "FoundationShim",
      swiftSettings: commonSwiftSettings),

    .target(
      name: "Utilities",
      dependencies: [
        .target(name: "FoundationShim"),
        .product(name: "Algorithms", package: "swift-algorithms"),
        .product(name: "Collections", package: "swift-collections"),
      ],
      swiftSettings: commonSwiftSettings),

    .target(
      name: "HostUtilities",
      dependencies: [
        .product(name: "Subprocess", package: "swift-subprocess")
      ],
      swiftSettings: commonSwiftSettings),

    .target(
      name: "Interpreter",
      dependencies: [
        "FrontEnd",
        .product(name: "Collections", package: "swift-collections"),
      ],
      swiftSettings: commonSwiftSettings),

    .testTarget(
      name: "CompilerTests",
      dependencies: [
        .target(name: "Driver"),
        .target(name: "FrontEnd"),
        .target(name: "HostUtilities"),
        .target(name: "StandardLibrary"),
        .target(name: "Utilities"),
        .product(name: "Subprocess", package: "swift-subprocess"),
      ],
      exclude: ["negative", "positive", "README.md"],
      swiftSettings: commonSwiftSettings,
      plugins: ["CompilerTestsPlugin"]),

    .testTarget(
      name: "CommandLineTests",
      dependencies: [
        .target(name: "hc"),
        .target(name: "FrontEnd"),
        .target(name: "HostUtilities"),
        .target(name: "Utilities"),
        .product(name: "ArgumentParser", package: "swift-argument-parser"),
        .product(name: "Subprocess", package: "swift-subprocess"),
      ],
      swiftSettings: commonSwiftSettings),

    .testTarget(
      name: "FrontEndTests",
      dependencies: [
        .target(name: "FrontEnd"),
        .target(name: "StandardLibrary"),
      ],
      swiftSettings: commonSwiftSettings),

    .testTarget(
      name: "BackEndTests",
      dependencies: [
        .target(name: "BackEnd"),
        .target(name: "Driver"),
        .target(name: "HostUtilities"),
        .target(name: "Utilities"),
      ],
      swiftSettings: commonSwiftSettings),

    .testTarget(
      name: "StableCollectionsTests",
      dependencies: [
        .target(name: "StableCollections")
      ],
      swiftSettings: commonSwiftSettings),

    .testTarget(
      name: "UtilitiesTests",
      dependencies: [
        .target(name: "HostUtilities"),
        .target(name: "Utilities"),
        .product(name: "Subprocess", package: "swift-subprocess"),
      ],
      swiftSettings: commonSwiftSettings),

    .testTarget(
      name: "InterpreterTests",
      dependencies: [
        "Interpreter", "FrontEnd", "Driver"
      ],
      resources: [
        .copy("InterpreterTestPrograms")
      ],
      swiftSettings: commonSwiftSettings),

    .plugin(
      name: "CompilerTestsPlugin",
      capability: .buildTool(),
      dependencies: [
        .target(name: "hc-tests"),
      ],
      packageAccess: true),

    .plugin(
      name: "GenerateStandardLibraryPlugin",
      capability: .buildTool(),
      dependencies: [
        .target(name: "hc-generate-stdlib"),
      ]),
  ])
