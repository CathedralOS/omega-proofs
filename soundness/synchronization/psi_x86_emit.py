"""Untrusted Linux x86-64 producer for one PSISYNC v1 reference worker."""

import argparse
import os
from pathlib import Path
import re
import struct


BASE = 0x400000
PAGE = 4096
ELF_HEADER = struct.Struct("<16sHHIQQQIHHHHHH")
PROGRAM_HEADER = struct.Struct("<IIQQQQQQ")
ENTRY = BASE + ELF_HEADER.size + PROGRAM_HEADER.size
TOKEN = re.compile(rb"(acquire|release|complete|wait):([1-9]|1[0-5])")


def encode_worker(reference: bytes) -> bytes:
    """Emit the complete worker without making a synchronization judgment."""
    line = reference.removesuffix(b"\n")
    if b"\n" in line:
        raise ValueError("expected exactly one worker")
    tokens = line.split(b" ")
    if len(tokens) > 64 or tokens[-1] != b"return":
        raise ValueError("expected at most 64 instructions including a final return")

    # EAX holds the lock bits and EDX the latched signal bits. Each backward
    # branch returns to the BT that reads the requested bit.
    code = bytearray.fromhex("31 c0 31 d2")
    for position, token in enumerate(tokens[:-1], 1):
        match = TOKEN.fullmatch(token)
        if match is None:
            raise ValueError(f"invalid instruction at position {position}")
        op, identity = match.groups()
        bit = int(identity)
        if op == b"acquire":
            code.extend((0x0F, 0xBA, 0xE0, bit, 0x72, 0xFA, 0x0F, 0xBA, 0xE8, bit))
        elif op == b"release":
            code.extend((0x0F, 0xBA, 0xE0, bit, 0x73, 0xFA, 0x0F, 0xBA, 0xF0, bit))
        elif op == b"complete":
            code.extend((0x0F, 0xBA, 0xEA, bit))
        elif op == b"wait":
            code.extend((0x0F, 0xBA, 0xE2, bit, 0x73, 0xFA))
    code.extend(bytes.fromhex("b8 3c 00 00 00 31 ff 0f 05"))
    return bytes(code)


def emit(reference: bytes) -> bytes:
    """Build a one-page ELF with one read/execute segment and no sections."""
    code = encode_worker(reference)
    header = ELF_HEADER.pack(
        b"\x7fELF\x02\x01\x01", 2, 62, 1, ENTRY, ELF_HEADER.size, 0, 0,
        ELF_HEADER.size, PROGRAM_HEADER.size, 1, 0, 0, 0,
    )
    segment = PROGRAM_HEADER.pack(1, 5, 0, BASE, BASE, PAGE, PAGE, PAGE)
    image = header + segment + code
    if len(image) > PAGE:
        raise ValueError("worker does not fit the load segment")
    return image.ljust(PAGE, b"\0")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path, metavar="REFERENCE.sync")
    parser.add_argument("output", type=Path, metavar="OUTPUT.elf")
    args = parser.parse_args()
    try:
        with args.reference.open("rb") as source:
            # Even 63 copies of the longest token fit in 1024 bytes.
            reference = source.read(1025)
        if len(reference) > 1024:
            raise ValueError("reference exceeds 1024 bytes")
        image = emit(reference)
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL
        with os.fdopen(os.open(args.output, flags, 0o400), "wb") as output:
            output.write(image)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
