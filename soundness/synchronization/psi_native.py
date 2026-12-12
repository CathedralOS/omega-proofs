"""Compile and exercise the PSISYNC x86-64 host with fixed deployment policy."""
import hashlib
import os
from pathlib import Path
import platform
import subprocess
import tempfile

import verify
from . import psi, psi_extension, psi_nested, psi_production, psi_x86_emit

SOURCE = psi.SOURCE
C = psi.CLASSICAL
Q = ("propext", "Quot.sound")
P = ("propext",)
MODULES = {
    "PsiElf": {
        "length_link": P, "layout_link": (), "layout_link_iff": (), "fetch_link": (),
        "padding_link": P, "region_link": (), "loaded_byte_link": P,
        "entry_byte_link": P, "identity_link": (),
    },
    "PsiX86Registers": {"bit_step": C, "zero_view": Q},
    "PsiX86Source": {k: C for k in (
        "source_unique", "source_advance", "source_done", "source_blocked", "source_step",
    )},
    "PsiX86": {},
    "PsiX86Refinement": {"blocked_retry": Q, "simulate": C},
    "PsiNativeGate": {"authorize_exact": C, "certified_bytes": C},
    "PsiNative": {k: C for k in (
        "execution_admitted", "reachable_iff", "stale_rejected", "missing_rejected",
        "refinement", "native_safe", "native_deadlock_free",
    )},
    "PsiNativeFetch": {"code_identity": C, "fetch_identity": C},
    "PsiNativeMemory": {
        "fetch_step": C, "mapping_exists": P, "fetch_refines": C, "mapped_progress": C,
    },
    "PsiNativeEntry": {"request_exact": C},
}
MODULES = {mod: {f"X64.{k}": v for k, v in proofs.items()} for mod, proofs in MODULES.items()}


def check_baseline():
    # A release regression check only. Runtime identity compares every byte.
    for line in (SOURCE / "PSISYNC-V3.sha256").read_text(encoding="ascii").splitlines():
        expected, filename = line.split()
        if hashlib.sha256((SOURCE / filename).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Frozen PSISYNC v3 source changed: {filename}")


def compile_core(lean, check_theorems, out, env):
    check_baseline()
    modules = {**psi.MODULES, **psi_nested.MODULES, **psi_production.MODULES, **MODULES}
    prefix = Path(verify.run([lean, "--print-prefix"], env=env).strip())
    for module, proofs in modules.items():
        report = verify.run(
            [lean, "-DwarningAsError=true", "-c", out / f"{module}.c",
             "-o", out / f"{module}.olean", f"{module}.lean"], cwd=SOURCE, env=env)
        check_theorems(report, {f"Omega.Synchronization.{k}": v for k, v in proofs.items()})
    verify.run(["cc", "-Wall", "-Wextra", "-Werror", "-O2", "-I", prefix / "include",
                "-c", "psi_native_linux.c", "-o", out / "launch.o"], cwd=SOURCE)
    leanc = prefix / "bin" / "leanc"
    verify.run([leanc, "-O2", "-c", *sorted(out.glob("*.c"))], cwd=out, env=env)
    return leanc


def build_host(lean, leanc, out, env, generation, source):
    if len(generation) != 16:
        raise ValueError("Expected a 16-byte generation")
    if len(source) > 1024:
        raise ValueError("Expected one reference worker")

    # Only fixed punctuation and decimal byte literals enter generated Lean.
    def literal(data):
        return "⟨#[" + ",".join(map(str, data)) + "]⟩"

    policy = out / "PsiNativePolicy.lean"
    policy.write_text(
        "import PsiNativeEntry\ndef deployment : Omega.Synchronization.X64.Policy :=\n"
        f"  ⟨{literal(generation)}, {literal(source)}⟩\n", encoding="utf-8")
    verify.run([lean, "-DwarningAsError=true", "-o", "PsiNativePolicy.olean",
                "-c", "PsiNativePolicy.c", policy.name], cwd=out, env=env)
    verify.run([lean, "-DwarningAsError=true", "-c", out / "PsiNativeKernel.c",
                "PsiNativeKernel.lean"], cwd=SOURCE, env=env)
    host = out / "omega-psi-native"
    verify.run([leanc, "-O2", "-o", host, "PsiNativePolicy.c", "PsiNativeKernel.c",
                *sorted(out.glob("*.o"))], cwd=out, env=env)
    return host


def check(lean, check_theorems, args, *, build=False):
    if (build and len(args) != 3) or (not build and args):
        raise ValueError("Use --psi-native or --psi-build-native GENERATION REFERENCE NEW-HOST")
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise ValueError("The v4 launcher requires Linux x86-64")
    with tempfile.TemporaryDirectory(prefix="omega-psi-native-") as tmp:
        out = Path(tmp)
        env = {**os.environ, "LEAN_PATH": tmp}
        leanc = compile_core(lean, check_theorems, out, env)
        if build:
            generation, reference, target = map(Path, args)
            host = build_host(lean, leanc, out, env, generation.read_bytes(), reference.read_bytes())
            psi_extension.publish(host, target)
        else:
            exercise(lean, leanc, out, env)


def exercise(lean, leanc, out, env):
    example = SOURCE / "examples"
    generation = bytes(range(16))
    current = out / "current"
    current.write_bytes(generation)
    ranks = (example / "saved.ranks").read_bytes()
    reference = (example / "saved.sync").read_bytes()
    saved = (example / "saved.psiterm").read_bytes()
    page = psi_x86_emit.emit(reference)
    host = build_host(lean, leanc, out, env, generation, reference)
    image, cert, elf = (out / name for name in ("input.psi", "input.psicert", "input.elf"))

    def run(*args, status=0, message=b""):
        result = subprocess.run([host, *args], stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=10)
        if (result.returncode, result.stdout.strip()) != (status, message):
            raise RuntimeError(f"Unexpected native result {result} (expected {status}, {message!r})")

    def trial(kind, data, evidence, candidate, *, accept=False):
        image.write_bytes(data)
        cert.write_bytes(evidence)
        elf.write_bytes(candidate)
        if accept:
            run(kind, image, cert, elf)
        else:
            run(kind, image, cert, elf, status=1, message=b"rejected (native admission)")

    def envelope(tag, source, data, proposal=ranks):
        return (b"PSICERT\x03" + proposal + bytes([tag]) + generation +
                bytes(v for b in source for v in (1, b)) + b"\0" + data)

    # Use v3's actual issuer for saved Psi. Also construct certificates
    # independently, including correctly framed but unsound proposals.
    verify.run([lean, "-DwarningAsError=true", "--run", "PsiProductionKernel.lean",
                "issue", "saved", current, example / "saved.sync", example / "saved.psiterm",
                example / "saved.ranks", cert], cwd=SOURCE, env=env)
    evidence = cert.read_bytes()
    if evidence != envelope(3, reference, saved):
        raise RuntimeError("Frozen v3 evidence format changed")
    trial("saved", saved, evidence, page, accept=True)
    run("saved", image, out / "absent", elf, status=1, message=b"rejected (file I/O)")
    run("saved", image, cert, elf, "resume", status=2,
        message=b"usage: omega-psi-native (v1|saved) IMAGE CERTIFICATE ELF")
    for kind in ("v2", "issue", "v1", "raw", "run"):
        trial(kind, saved, evidence, page)
    for wrong in (b"", ranks, evidence[:-1], evidence + b"\0",
                  evidence[:24] + bytes(16) + evidence[40:],
                  envelope(3, reference.rstrip(), saved)):
        trial("saved", saved, wrong, page)
    trial("saved", saved + b"\0", evidence, page)
    trial("saved", saved[:-1], envelope(3, reference, saved[:-1]), page)
    for wrong in (page[:-1], page + b"\0", psi_x86_emit.emit(b"return\n")):
        trial("saved", saved, evidence, wrong)
    # Change each header byte, every instruction byte and both ends of padding.
    end = 120 + len(psi_x86_emit.encode_worker(reference))
    for offset in [*range(end + 1), 4095]:
        changed = bytearray(page)
        changed[offset] ^= 1
        trial("saved", saved, evidence, changed)

    def compact(count, ops):
        return b"PSISYNC\x01\x01" + bytes([count + 1]) + ops + b"\x06\0"

    row = compact(4, bytes([170, 1, 171, 1, 172, 2, 173, 2]))
    trial("v1", row, envelope(1, reference, row), page, accept=True)
    other = reference.replace(b":2", b":3")
    alt = compact(4, bytes([170, 1, 171, 1, 172, 3, 173, 3]))
    trial("v1", alt, envelope(1, other, alt), psi_x86_emit.emit(other))

    # Rebuild with distinct pinned references. Reusing the policy from
    # an earlier test would cause even a correct positive control to fail.
    for source, data, ok in (
        (b"return\n", compact(0, b""), True),
        (b"complete:15 " * 62 + b"wait:15 return\n",
         compact(63, bytes([172, 15]) * 62 + bytes([173, 15])), True),
        (b"wait:2 return\n", compact(1, bytes([173, 2])), False),
        (b"acquire:1 acquire:1 return\n", compact(2, bytes([170, 1, 170, 1])), False),
        (b"release:1 return\n", compact(1, bytes([171, 1])), False),
        (b"acquire:1 acquire:2 release:2 release:1 return\n",
         compact(4, bytes([170, 1, 170, 2, 171, 2, 171, 1])), True),
    ):
        host = build_host(lean, leanc, out, env, generation, source)
        candidate = psi_x86_emit.emit(source)
        trial("v1", data, envelope(1, source, data), candidate, accept=ok)
        if source.startswith(b"acquire:1 acquire:2 "):
            trial("v1", data, envelope(1, source, data, bytes(15)), candidate)
    multi = (example / "two-workers.sync").read_bytes()
    data = (example / "two-workers.psisync").read_bytes()
    host = build_host(lean, leanc, out, env, generation, multi)
    trial("v1", data, envelope(1, multi, data, (example / "two-workers.ranks").read_bytes()), page)
    print("PSISYNC v4 Linux x86-64 execution and rejection checks passed.", flush=True)
