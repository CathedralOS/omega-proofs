// Linux x86-64 host boundary for the cooperative synchronization runtime.
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

#if !defined(__linux__) || !defined(__x86_64__) || defined(__ILP32__)
#error "PSISYNC cooperative primitives require Linux x86-64"
#endif

enum { SLOT_COUNT = 48, SLOT_BYTES = 13 };
extern const uint8_t omega_psi_coop_bits[SLOT_COUNT][SLOT_BYTES]
    __attribute__((visibility("hidden")));
typedef unsigned __int128 (*primitive)(uint32_t);

LEAN_EXPORT lean_obj_res omega_psi_coop_call(b_lean_obj_arg expected, uint32_t slot,
                                            uint32_t input) {
    uint64_t result = UINT64_MAX;
    if (slot < SLOT_COUNT && lean_sarray_size(expected) == SLOT_BYTES &&
        lean_sarray_elem_size(expected) == 1) {
        // Compare the bytes at the exact address used for the call. Only
        // the link-time table is executable. The caller supplies data.
        const uint8_t *entry = omega_psi_coop_bits[slot];
        if (memcmp(entry, lean_sarray_cptr(expected), SLOT_BYTES) == 0) {
            const unsigned __int128 pair = ((primitive)entry)(input);
            const uint64_t word = (uint64_t)pair;
            const uint64_t carry = (uint64_t)(pair >> 64);
            if (word <= UINT32_MAX && carry <= 1) {
                result = word | (carry << 32);
            }
        }
    }
    return lean_io_result_mk_ok(lean_box_uint64(result));
}

// A fresh copy lets Lean validate the complete linked table before launch.
LEAN_EXPORT lean_obj_res omega_psi_coop_table(void) {
    const size_t size = sizeof omega_psi_coop_bits;
    lean_obj_res bytes = lean_alloc_sarray(1, size, size);
    memcpy(lean_sarray_cptr(bytes), omega_psi_coop_bits, size);
    return lean_io_result_mk_ok(bytes);
}
