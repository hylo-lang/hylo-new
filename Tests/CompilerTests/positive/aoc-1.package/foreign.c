#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/// Allocates `*size` bytes of uninitialized storage aligned to `*alignment` and stores its
/// address in `*result`, terminating the program if allocation fails.
///
/// - Requires: `*size >= 0` and `*alignment` is a positive power of two.
/// - Ensures: `*result` is a non-null multiple of `*alignment` addressing at least `*size` bytes
///   of uninitialized storage.
/// - Note: the caller owns the storage and must release it with `hylo_aligned_free_indirect`
///   exactly once.
void hylo_aligned_malloc_indirect(
  intptr_t const* size, intptr_t const* alignment, void** result
) {
  // Allocating 0 bytes may legally return NULL, which would be indistinguishable from failure.
  size_t n = (*size == 0) ? 1 : (size_t)*size;
  size_t a = (size_t)*alignment;

#ifdef _WIN32
  // The MSVC runtime has no `aligned_alloc`.
  *result = _aligned_malloc(n, a);
#else
  *result = aligned_alloc(a, n);
#endif

  if (*result == NULL) {
    fprintf(stderr, "Memory allocation failed\n");
    exit(EXIT_FAILURE);
  }
}

/// Deallocates the storage at `*address`; does nothing if `*address` is NULL.
///
/// - Requires: `*address` is NULL or was returned by `hylo_aligned_malloc_indirect` and has not
///   been deallocated yet.
void hylo_aligned_free_indirect(void* const* address) {
#ifdef _WIN32
  _aligned_free(*address);
#else
  free(*address);
#endif
}


void hylo_print_int_indirect(intptr_t const* n, void* r) {
  printf("%d", (int)*n);
} 
