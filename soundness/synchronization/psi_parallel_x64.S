// SysV x86-64. RDI points to a 32-bit cell. Return the previous bit in EAX.
.text
.p2align 4
.globl omega_psi_parallel_bits
.hidden omega_psi_parallel_bits
.type omega_psi_parallel_bits, @function
omega_psi_parallel_bits:
    lock btsl $0, (%rdi)
    setc %al
    movzbl %al, %eax
    ret

    lock btrl $0, (%rdi)
    setc %al
    movzbl %al, %eax
    ret

    xorl %eax, %eax
    lock xaddl %eax, (%rdi)
    ret
    .fill 5, 1, 0x90
.size omega_psi_parallel_bits, . - omega_psi_parallel_bits
.if (. - omega_psi_parallel_bits) != 3 * 12
    .error "incorrect x86-64 parallel primitive table size"
.endif
.section .note.GNU-stack,"",@progbits
