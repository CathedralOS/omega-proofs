// SysV x86-64. EDI supplies the word. RAX returns the updated word and
// RDX returns the old bit. Keep all 48 entries consecutive and unpadded.
.text
.p2align 4
.globl omega_psi_coop_bits
.hidden omega_psi_coop_bits
.type omega_psi_coop_bits, @function
omega_psi_coop_bits:
    // BT, BTS, BTR on EAX, each with an immediate bit index.
    .irp operand, 0xe0, 0xe8, 0xf0
        .irp bit, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15
            movl %edi, %eax
            .byte 0x0f, 0xba, \operand, \bit
            setc %dl
            movzbl %dl, %edx
            ret
        .endr
    .endr
.size omega_psi_coop_bits, . - omega_psi_coop_bits
.if (. - omega_psi_coop_bits) != 48 * 13
    .error "incorrect cooperative primitive table size"
.endif
.section .note.GNU-stack,"",@progbits
