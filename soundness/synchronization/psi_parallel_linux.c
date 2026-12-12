// Linux host boundary for the parallel worker profile.
#define _GNU_SOURCE
#include <lean/lean.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <string.h>

#if defined(__aarch64__)
#include <asm/hwcap.h>
#include <sys/auxv.h>
#endif

enum { SLOT_COUNT = 3, SLOT_BYTES = 12, SET = 0, CLEAR = 1, READ = 2 };
extern const uint8_t omega_psi_parallel_bits[SLOT_COUNT][SLOT_BYTES]
    __attribute__((visibility("hidden")));
typedef uint32_t (*primitive)(_Atomic uint32_t *);

// Each worker sees the same process-local cells. No reset or rebinding is
// possible while a worker is live. A new run needs a fresh process.
typedef struct {
    _Alignas(128) _Atomic uint32_t word;
} cell;
_Static_assert(sizeof(_Atomic uint32_t) == 4, "the assembly operates on 32-bit cells");
static cell cells[32];

static uint32_t architecture(void) {
#if defined(__linux__) && defined(__x86_64__) && !defined(__ILP32__)
    return 1;
#elif defined(__linux__) && defined(__AARCH64EL__) && !defined(__ILP32__)
    return (getauxval(AT_HWCAP) & HWCAP_ATOMICS) != 0 ? 2 : 0;
#else
    return 0;
#endif
}

LEAN_EXPORT lean_obj_res omega_psi_parallel_arch(void) {
    return lean_io_result_mk_ok(lean_box_uint32(architecture()));
}

LEAN_EXPORT lean_obj_res omega_psi_parallel_cpus(void) {
    cpu_set_t allowed;
    CPU_ZERO(&allowed);
    uint32_t count = 0;
    if (sched_getaffinity(0, sizeof allowed, &allowed) == 0) {
        count = (uint32_t)CPU_COUNT(&allowed);
    }
    return lean_io_result_mk_ok(lean_box_uint32(count));
}

LEAN_EXPORT lean_obj_res omega_psi_parallel_table(void) {
    const size_t size = sizeof omega_psi_parallel_bits;
    lean_obj_res bytes = lean_alloc_sarray(1, size, size);
    memcpy(lean_sarray_cptr(bytes), omega_psi_parallel_bits, size);
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res omega_psi_parallel_call(b_lean_obj_arg expected, uint32_t slot,
                                                uint32_t addr) {
    const int lock = 1 <= addr && addr <= 15 && (slot == SET || slot == CLEAR);
    const int signal = 17 <= addr && addr <= 31 && (slot == SET || slot == READ);
    uint32_t result = UINT32_MAX;
    if ((lock || signal) && architecture() != 0 && lean_sarray_elem_size(expected) == 1 &&
        lean_sarray_size(expected) == SLOT_BYTES) {
        // Match all bytes, including padding, at the actual target address.
        const uint8_t *entry = omega_psi_parallel_bits[slot];
        if (memcmp(entry, lean_sarray_cptr(expected), SLOT_BYTES) == 0) {
            uint32_t old = ((primitive)entry)(&cells[addr].word);
            if (old <= 1) {
                result = old;
            }
        }
    }
    return lean_io_result_mk_ok(lean_box_uint32(result));
}
