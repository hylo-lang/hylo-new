# The Hylo Language

[![codecov](https://codecov.io/github/hylo-lang/hylo-new/graph/badge.svg?token=2auHoqmMSq)](https://codecov.io/github/hylo-lang/hylo-new)

Hylo is a [safe-by-default](Docs/#safe-by-default) language for writing programs at scale, with a simple and well-founded programming model based on the following core principles:

## Core Principles

- Every feature pulls real, measurable weight. Features add complexity that ripples and propagate through a language. This cost must be justified by real use cases that are unreasonable to express differently.
unsafe is not a bad word. Hylo does not aim to cover every possible edge cases in the safe subset.
- Mutable value semantics matters. Reference semantics, even constrained by a design that upholds safety, impedes the ability to completely understand code in terms of the documentation of the components named in that code.
- Generic programming matters. Support for generic programming must be principled and orthogonal to all other features.

To learn more, visit https://hylo-lang.org/.

## Building Instructions

The Hylo compiler is written in Swift, links against [LLVM 23](https://github.com/hylo-lang/llvm-build), and can be
built using the Swift Package Manager from the Swift 6.3.2 toolchain or later. For detailed setup instructions,
see [Building Instructions](https://hylo-lang.org/docs/contributing/building-the-compiler/) on our website.

## The Hylo Compiler's Runtime Dependencies
`hc` uses `clang` for linking, resolving them from PATH. On macOS, you will need `xcrun`
on PATH so the compiler can find the SDK.

## Environment Variables

- `HYLO_DEFAULT_CACHE_ROOT`: the directory in which `hc` saves its module cache by default.
