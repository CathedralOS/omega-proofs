// AAPCS64. X0 points to a 32-bit cell. Return the previous bit in W0.
// The host must check HWCAP_ATOMICS before executing these LSE instructions.
.arch armv8.1-a+lse
.text
.p2align 4
.globl omega_psi_parallel_bits
.hidden omega_psi_parallel_bits
.type omega_psi_parallel_bits, %function
omega_psi_parallel_bits:
    mov w1, #1
    swpal w1, w0, [x0]
    ret

    mov w1, #0
    swpal w1, w0, [x0]
    ret

    ldar w0, [x0]
    ret
    nop
.size omega_psi_parallel_bits, . - omega_psi_parallel_bits
.if (. - omega_psi_parallel_bits) != 3 * 12
    .error "incorrect AArch64 parallel primitive table size"
.endif
.section .note.GNU-stack,"",%progbits
