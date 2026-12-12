"""Cross-assemble the AArch64 cell primitives and test their ABI under QEMU.

Run this standalone check from the proofs checkout with qemu-aarch64 in
PATH or pass --qemu PATH. It needs only the pinned Lean toolchain and QEMU.
The emulated guest links the production assembly directly, without libc.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile


SOURCE = Path(__file__).resolve().parent
HARNESS = r"""
typedef unsigned int word;
typedef word (*primitive)(volatile word *);
extern const unsigned char omega_psi_parallel_bits[3][12];
static const word expected[3][3] = {
    {0x52800021, 0xb8e18000, 0xd65f03c0}, // MOV #1, SWPAL, RET
    {0x52800001, 0xb8e18000, 0xd65f03c0}, // MOV #0, SWPAL, RET
    {0x88dffc00, 0xd65f03c0, 0xd503201f}, // LDAR, RET, NOP
};

static int check(void) {
    for (word slot = 0; slot < 3; ++slot) {
        const unsigned char *entry = omega_psi_parallel_bits[slot];
        const unsigned char *want = (const unsigned char *)expected[slot];
        for (word i = 0; i < 12; ++i) {
            if (entry[i] != want[i]) return 1;
        }
    }
    for (word slot = 0; slot < 3; ++slot) {
        primitive op = (primitive)omega_psi_parallel_bits[slot];
        for (word before = 0; before <= 1; ++before) {
            volatile word cells[3] = {0x55555555, before, 0xaaaaaaaa};
            word after = slot == 2 ? before : 1 - slot;
            if (op(&cells[1]) != before || cells[1] != after) return 2;
            if (op(&cells[1]) != after || cells[1] != after) return 3;
            if (cells[0] != 0x55555555 || cells[2] != 0xaaaaaaaa) return 4;
        }
    }
    return 0;
}

void _start(void) {
    register long status __asm__("x0") = check();
    register long exit_nr __asm__("x8") = 93;
    __asm__ volatile("svc 0" : : "r"(status), "r"(exit_nr) : "memory");
    __builtin_unreachable();
}
"""


def check(lean="lean", qemu="qemu-aarch64"):
    emulator = shutil.which(qemu)
    if not emulator:
        raise FileNotFoundError(f"Install qemu-user or specify --qemu PATH to run {qemu}")
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
    clang = prefix / "bin" / "clang"
    linker = prefix / "bin" / "ld.lld"
    with tempfile.TemporaryDirectory(prefix="psi-arm64-") as directory:
        out = Path(directory)
        (out / "check.c").write_text(HARNESS, encoding="ascii")
        commands = [
            [clang, "--target=aarch64-linux-gnu", "-ffreestanding", "-fno-stack-protector",
             "-O2", "-Wall", "-Wextra", "-Werror", "-c", "check.c"],
            [clang, "--target=aarch64-linux-gnu", "-c", SOURCE / "psi_parallel_arm64.S",
             "-o", "cells.o"],
            [linker, "-m", "aarch64elf", "-static", "-e", "_start", "check.o", "cells.o",
             "-o", "arm-check"],
            [Path(emulator).resolve(), "-cpu", "max", out / "arm-check"],
        ]
        for command in commands:
            subprocess.run(command, cwd=out, check=True, timeout=30)
    print("ARM64 LSE emulation passed 36 linked bytes and 12 cell operations.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qemu", default="qemu-aarch64", help="Path to the QEMU user-mode emulator")
    args = parser.parse_args()
    check(qemu=args.qemu)
