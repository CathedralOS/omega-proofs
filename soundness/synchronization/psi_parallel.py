"""Build and exercise the PSISYNC parallel worker runtime."""
import hashlib
import os
from pathlib import Path
import platform
import subprocess
import tempfile

import verify
from . import psi, psi_coop, psi_extension, psi_native, psi_nested, psi_production

SOURCE = psi.SOURCE
C = psi.CLASSICAL
Q = ("propext", "Quot.sound")
P = ("propext",)
SCOPES = {
    "PsiScopes": {"cost_exact": Q, "fits_exact": Q, "lower_exact": C, "admission": C},
    "PsiScopesSafety": {"verify_exact": C, "check_exact": C, "source_checked": C,
                        "scope_entry": C, "scope_exit": C, "repeat_entry": (), "repeat_return": ()},
}
PARALLEL = {
    "PsiParallelISA": {"fetch": (), "perform_exact": Q, "linearization": C,
                       "table_execution": C, "interference": C},
    "PsiParallelMemory": {
        "background_cells": (), "background_stable": (), "forwarded": C, "bypass": C,
        "drain_fifo": P, "atomic_exact": Q, "disjoint_bytes": Q, "x64_drains": Q,
        "arm_private": Q, "atomic_visible": Q, "other_cell": Q,
    },
    "PsiParallelCells": {"valid_request": C, "response_exact": C, "changed_exact": C,
                         "refusal_stable": C, "access_exact": Q},
    "PsiParallelGate": {"start_exact": C, "prepare_exact": C},
    "PsiParallelRefinement": {"preserve": C, "refinement": C},
    "PsiParallelSafety": {name: C for name in (
        "attempt_exact", "parallel_deadlock_free", "suspended_safe", "ownership",
        "execution_admitted", "primitive_safe", "stale_rejected", "missing_rejected", "scoped_safe",
    )},
    "PsiParallelHost": {"error_rejected": C, "dispatch_exact": C, "reply_exact": C},
    "PsiParallelFair": {"accounting": C, "fair_completion": C,
                        "service_fair": P, "workers_return": C},
    "PsiParallelProgress": {"lift_step": C, "schedules": C, "progress": C},
}
MODULES = {mod: {f"{ns}.{key}": value for key, value in proofs.items()}
           for ns, group in (("Psi.Scopes", SCOPES), ("Parallel", PARALLEL))
           for mod, proofs in group.items()}


def check_boundary():
    pinned = {"PsiParallelKernel.lean", "psi_parallel_linux.c",
              "psi_parallel_x64.S", "psi_parallel_arm64.S"}
    for line in (SOURCE / "PSISYNC-PARALLEL.sha256").read_text(encoding="ascii").splitlines():
        expected, name = line.split()
        if name not in pinned or hashlib.sha256((SOURCE / name).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"Parallel host boundary changed: {name}")
        pinned.remove(name)
    if pinned:
        raise RuntimeError(f"Missing parallel trust entries: {sorted(pinned)}")
    for module in MODULES:
        text = (SOURCE / f"{module}.lean").read_text(encoding="utf-8")
        if "@[extern" in text or "implemented_by" in text:
            raise RuntimeError(f"Unexpected foreign implementation in {module}")


def compile_core(lean, check_theorems, out, env, arch):
    psi_native.check_baseline()
    psi_coop.check_boundary()
    check_boundary()
    modules = {**psi.MODULES, **psi_nested.MODULES, **psi_production.MODULES,
               "PsiX86Registers": psi_native.MODULES["PsiX86Registers"],
               "PsiCoopShared": psi_coop.MODULES["PsiCoopShared"],
               "PsiCoopBounds": psi_coop.MODULES["PsiCoopBounds"], **MODULES}
    prefix = Path(verify.run([lean, "--print-prefix"], env=env).strip())
    for module, proofs in modules.items():
        report = verify.run(
            [lean, "-DwarningAsError=true", "-c", out / f"{module}.c",
             "-o", out / f"{module}.olean", f"{module}.lean"], cwd=SOURCE, env=env)
        check_theorems(report, {f"Omega.Synchronization.{k}": v for k, v in proofs.items()})
    leanc = prefix / "bin" / "leanc"
    verify.run([leanc, "-O2", "-c", *sorted(out.glob("*.c"))], cwd=out, env=env)
    verify.run(["cc", "-Wall", "-Wextra", "-Werror", "-O2", "-I", prefix / "include",
                "-c", "psi_parallel_linux.c", "-o", out / "abi.o"], cwd=SOURCE)
    verify.run(["cc", "-c", f"psi_parallel_{arch}.S", "-o", out / "bits.o"], cwd=SOURCE)
    return leanc


def build_host(lean, leanc, out, env, generation, source, mode):
    if mode not in ("v1", "v2", "saved", "scoped"):
        raise ValueError("Expected v1, v2, saved or scoped")
    if len(generation) != 16 or not 1 <= len(source) <= 16384:
        raise ValueError("Expected a 16-byte generation and a 1..16384-byte reference")

    def literal(data):
        return "⟨#[" + ",".join(map(str, data)) + "]⟩"

    # Only decimal byte literals enter generated Lean. Chunk larger policies.
    pieces = [literal(source[i:i+128]) for i in range(0, len(source), 128)]
    chunks = "".join(f"private def chunk{i} : ByteArray := {value}\n"
                     for i, value in enumerate(pieces))
    names = ", ".join(f"chunk{i}" for i in range(len(pieces)))
    policy = out / "PsiParallelPolicy.lean"
    policy.write_text(
        chunks + f'def pinnedMode := "{mode}"\n'
        f"def pinnedGeneration : ByteArray := {literal(generation)}\n"
        f"def pinnedReference : ByteArray := ([{names}] : List ByteArray).foldl (· ++ ·) .empty\n",
        encoding="utf-8")
    verify.run([lean, "-DwarningAsError=true", "-o", "PsiParallelPolicy.olean",
                "-c", "PsiParallelPolicy.c", policy.name], cwd=out, env=env)
    verify.run([lean, "-DwarningAsError=true", "-c", out / "PsiParallelKernel.c",
                "PsiParallelKernel.lean"], cwd=SOURCE, env=env)
    host = out / "omega-psi-parallel"
    verify.run([leanc, "-O2", "-o", host, "PsiParallelPolicy.c", "PsiParallelKernel.c",
                *sorted(out.glob("*.o"))], cwd=out, env=env)
    return host


def check(lean, check_theorems, args, *, build=False):
    if (build and len(args) != 4) or (not build and args):
        raise ValueError("Use --psi-parallel or --psi-build-parallel MODE GENERATION SOURCE NEW-HOST")
    arch = {"x86_64": "x64", "aarch64": "arm64"}.get(platform.machine())
    if platform.system() != "Linux" or arch is None:
        raise ValueError("Parallel execution requires Linux x86-64 or AArch64 with LSE")
    with tempfile.TemporaryDirectory(prefix="omega-psi-parallel-") as tmp:
        out = Path(tmp)
        env = {**os.environ, "LEAN_PATH": tmp}
        leanc = compile_core(lean, check_theorems, out, env, arch)
        if build:
            mode, gen, source, target = args
            host = build_host(lean, leanc, out, env, Path(gen).read_bytes(),
                              Path(source).read_bytes(), mode)
            psi_extension.publish(host, Path(target))
        else:
            exercise(lean, leanc, out, env, arch)


def exercise(lean, leanc, out, env, arch):
    verify.run([lean, "-DwarningAsError=true", "-c", out / "abi_test.c", "PsiParallelAbiTest.lean"],
               cwd=SOURCE, env=env)
    verify.run([leanc, "-O2", "-o", "abi-test", "abi_test.c", "abi.o", "bits.o"], cwd=out, env=env)
    print(verify.run([out / "abi-test"]).strip(), flush=True)
    example = SOURCE / "examples"
    epoch = out / "generation"
    generation = bytes(range(16))
    epoch.write_bytes(generation)
    image, cert = out / "test.psi", out / "test.psicert"
    run = [lean, "-DwarningAsError=true", "--run"]
    verify.run([*run, "PsiScopesRun.lean", example / "scoped.scoped", out / "expanded.sync",
                out / "expanded.psisync"], cwd=SOURCE, env=env)
    for suffix in ("sync", "psisync"):
        if (out / f"expanded.{suffix}").read_bytes() != (example / f"scoped.{suffix}").read_bytes():
            raise RuntimeError("Unexpected scoped expansion")

    def envelope(ref, program, proposal=bytes(15), tag=2, gen=generation):
        return (b"PSICERT\x03" + proposal + bytes([tag]) + gen +
                bytes(v for b in ref for v in (1, b)) + b"\0" + program)

    def expect(host, policy, status, messages, prefix=(), evidence=cert):
        result = subprocess.run([*prefix, host, policy, image, evidence], stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=15)
        if result.returncode != status or result.stdout.strip() not in [msg.encode() for msg in messages]:
            raise RuntimeError(f"Unexpected parallel result {result}, expected {status} {messages}")

    rejected = ["rejected (parallel admission)"]
    for name, mode, workers, delivered, skipped in (
        ("two-workers", "v1", 2, (2,), (2,)),
        ("saved", "saved", 1, (4,), (4,)),
        ("scoped", "scoped", 2, (20, 24), (20, 24)),
        ("cooperative", "v2", 3, (20, 24), (4, 8)),
    ):
        fmt = "v2" if mode == "scoped" else mode
        suffix = "psiterm" if mode == "saved" else "psisync"
        ref = example / f"{name}.sync"
        source = (example / f"{name}.scoped" if mode == "scoped" else ref).read_bytes()
        program = example / f"{name}.{suffix}"
        ranks = example / f"{name}.ranks"
        issued = out / f"{name}.psicert"
        verify.run([*run, "PsiProductionKernel.lean", "issue", fmt, epoch, ref, program, ranks,
                    issued], cwd=SOURCE, env=env)
        host = build_host(lean, leanc, out, env, generation, source, mode)
        code = program.read_bytes()
        evidence = issued.read_bytes()
        image.write_bytes(code)
        cert.write_bytes(evidence)
        for policy, values in (("deliver", delivered), ("skip", skipped)):
            for _ in range(8):
                expect(host, policy, 0, [f"completed (workers={workers}, signals={v})" for v in values])
        expect(host, "raw", 2, [""])
        expect(host, "skip", 1, ["rejected (file I/O)"], evidence=out / "missing")
        expect(host, "deliver", 1, rejected, ["taskset", "-c", str(min(os.sched_getaffinity(0)))])
        reference = ref.read_bytes()
        tag = {"v1": 1, "v2": 2, "saved": 3}[fmt]
        proposal = ranks.read_bytes()
        if evidence != envelope(reference, code, proposal, tag):
            raise RuntimeError(f"Changed v3 issuer framing for {mode}")
        for bad in (b"", proposal, evidence[:-1], evidence + b"\0",
                    envelope(reference, code, proposal, tag, bytes(16)),
                    envelope(reference, code, proposal, 0),
                    envelope(reference.rstrip(), code, proposal, tag)):
            cert.write_bytes(bad)
            expect(host, "deliver", 1, rejected)
        if mode in ("v2", "scoped"):
            cert.write_bytes(envelope(reference, code, bytes(15)))
            expect(host, "deliver", 1, rejected)
            # Correctly framed, decodable, but a different publication.
            changed = code.replace(b"\xac\x04", b"\xac\x05")
            image.write_bytes(changed)
            cert.write_bytes(envelope(reference, changed, proposal))
            expect(host, "deliver", 1, rejected)
        for altered in (code[:-1], code + b"\0", bytes([code[0] ^ 1]) + code[1:]):
            image.write_bytes(altered)
            for e in (evidence, envelope(reference, altered, proposal, tag)):
                cert.write_bytes(e)
                expect(host, "skip", 1, rejected)
        print(f"Parallel {mode} execution and admission controls passed", flush=True)

    # Reuse the valid v2 deployment below to isolate changed linked code.
    valid = source, mode, code, evidence

    # Maximal rows contend for the same lock and publish the same signal.
    ref = (b"acquire:15 release:15 " * 31 + b"complete:15 return\n") * 16
    code = b"PSISYNC\x02\x10" + (b"\x40" + b"\xaa\x0f\xab\x0f" * 31 + b"\xac\x0f\x06\0") * 16
    host = build_host(lean, leanc, out, env, generation, ref, "v2")
    image.write_bytes(code)
    cert.write_bytes(envelope(ref, code))
    for _ in range(16):
        expect(host, "deliver", 0, ["completed (workers=16, signals=32768)"])

    # Even perfect framing cannot authorize an unsupported wait.
    ref = b"wait:1 return\nreturn\n"
    code = b"PSISYNC\x02\x02\x02\xad\x01\x06\0\x01\x06\0"
    host = build_host(lean, leanc, out, env, generation, ref, "v2")
    image.write_bytes(code)
    cert.write_bytes(envelope(ref, code))
    expect(host, "deliver", 1, rejected)

    # Change only unused padding in a temporary copy of the linked table.
    assembly = (SOURCE / f"psi_parallel_{arch}.S").read_text()
    changed = out / "changed.S"
    changed.write_text(assembly.replace("0x90", "0x91") if arch == "x64" else
                       assembly.replace("    nop", "    yield"))
    verify.run(["cc", "-c", changed, "-o", out / "bits.o"])
    source, mode, code, evidence = valid
    host = build_host(lean, leanc, out, env, generation, source, mode)
    image.write_bytes(code)
    cert.write_bytes(evidence)
    expect(host, "deliver", 1, rejected)
    print("Parallel contention, unsafe wait and changed table controls passed", flush=True)
