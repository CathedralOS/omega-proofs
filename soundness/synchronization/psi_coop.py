"""Single-lane PSISYNC v4.1 proof, ABI checks, and pinned host build."""
import hashlib
import os
from pathlib import Path
import platform
import subprocess
import tempfile

import verify
from . import psi, psi_extension, psi_native, psi_nested, psi_production

SOURCE = psi.SOURCE
C = psi.CLASSICAL
Q = ("propext", "Quot.sound")
MODULES = {
    "PsiCoopISA": {k: C for k in ("primitive_abi", "invoke_exact", "primitive_suffix", "primitive_progress")},
    "PsiCoopTable": {"table_size": Q, "slot_lt": Q, "fetch": Q},
    "PsiCoopShared": {"initial_agrees": C, "preserve": C},
    "PsiCoopBounds": {"index_lt": Q, "advance": C},
    "PsiCoopStep": {"step_exact": C},
    "PsiCoopAdmission": {k: C for k in (
        "start_exact", "initial_ids", "refinement", "execution_admitted",
        "stale_rejected", "missing_rejected",
    )},
    "PsiCoopSafety": {k: C for k in (
        "schedules", "capacity", "deadlock_free", "frames", "enabled", "shorter",
    )},
    "PsiCoopScheduler": {"selectable": Q, "fallback": C, "checked_exact": Q, "linked_call": C},
    "PsiCoopInterleave": {"interleave": ("propext",), "all_interleavings": C},
    "PsiCoopDriver": {"drive_safe": C, "drive_complete": C},
    "PsiCoopEntry": {k: C for k in (
        "primitive_safe", "commit_safe", "launch_exact", "run_safe", "run_iff",
    )},
    "PsiCoopCoverage": {"initial_bound": C, "coverage": C},
}
MODULES = {mod: {f"Coop.{key}": value for key, value in thms.items()}
           for mod, thms in MODULES.items()}


def check_boundary():
    # Release review boundary. The executable checks the actual linked bytes.
    pinned = {"PsiX86Registers.lean", "PsiCoopKernel.lean", "psi_coop_linux.c", "psi_coop_bits.S"}
    for line in (SOURCE / "PSISYNC-V4.1.sha256").read_text(encoding="ascii").splitlines():
        expected, name = line.split()
        if name not in pinned:
            raise RuntimeError(f"Unexpected native trust entry: {name}")
        pinned.remove(name)
        if hashlib.sha256((SOURCE / name).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"PSISYNC native boundary changed: {name}")
    if pinned:
        raise RuntimeError(f"Missing native trust entries: {sorted(pinned)}")
    for module in MODULES:
        text = (SOURCE / f"{module}.lean").read_text(encoding="utf-8")
        if "@[extern" in text or "implemented_by" in text:
            raise RuntimeError(f"Unexpected foreign implementation in {module}")


def compile_core(lean, check_theorems, out, env):
    psi_native.check_baseline()
    check_boundary()
    modules = {**psi.MODULES, **psi_nested.MODULES, **psi_production.MODULES,
               "PsiX86Registers": psi_native.MODULES["PsiX86Registers"], **MODULES}
    prefix = Path(verify.run([lean, "--print-prefix"], env=env).strip())
    for module, proofs in modules.items():
        report = verify.run(
            [lean, "-DwarningAsError=true", "-c", out / f"{module}.c",
             "-o", out / f"{module}.olean", f"{module}.lean"], cwd=SOURCE, env=env)
        check_theorems(report, {f"Omega.Synchronization.{k}": v for k, v in proofs.items()})
    leanc = prefix / "bin" / "leanc"
    verify.run([leanc, "-O2", "-c", *sorted(out.glob("*.c"))], cwd=out, env=env)
    verify.run(["cc", "-Wall", "-Wextra", "-Werror", "-O2", "-I", prefix / "include",
                "-c", "psi_coop_linux.c", "-o", out / "abi.o"], cwd=SOURCE)
    verify.run(["cc", "-c", "psi_coop_bits.S", "-o", out / "bits.o"], cwd=SOURCE)
    return leanc


def build_host(lean, leanc, out, env, generation, source):
    if len(generation) != 16 or not 1 <= len(source) <= 16384:
        raise ValueError("Expected a 16-byte generation and a 1..16384-byte v2 reference")

    def literal(data):
        return "⟨#[" + ",".join(map(str, data)) + "]⟩"

    # Only decimal byte literals enter generated Lean. Chunk larger policies.
    pieces = [literal(source[i:i+128]) for i in range(0, len(source), 128)]
    chunks = "".join(f"private def chunk{i} : ByteArray := {value}\n"
                     for i, value in enumerate(pieces))
    names = ", ".join(f"chunk{i}" for i in range(len(pieces)))
    policy = out / "PsiCoopPolicy.lean"
    policy.write_text(
        chunks + f"def pinnedGeneration : ByteArray := {literal(generation)}\n"
        f"def pinnedReference : ByteArray := ([{names}] : List ByteArray).foldl (· ++ ·) .empty\n",
        encoding="utf-8")
    verify.run([lean, "-DwarningAsError=true", "-o", "PsiCoopPolicy.olean",
                "-c", "PsiCoopPolicy.c", policy.name], cwd=out, env=env)
    verify.run([lean, "-DwarningAsError=true", "-c", out / "PsiCoopKernel.c",
                "PsiCoopKernel.lean"], cwd=SOURCE, env=env)
    host = out / "omega-psi-coop"
    verify.run([leanc, "-O2", "-o", host, "PsiCoopPolicy.c", "PsiCoopKernel.c",
                *sorted(out.glob("*.o"))], cwd=out, env=env)
    return host


def check(lean, check_theorems, args, *, build=False):
    if (build and len(args) != 3) or (not build and args):
        raise ValueError("Use --psi-coop or --psi-build-coop GENERATION REFERENCE NEW-HOST")
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise ValueError("PSISYNC cooperative execution requires Linux x86-64")
    with tempfile.TemporaryDirectory(prefix="omega-psi-coop-") as tmp:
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
    verify.run([lean, "-DwarningAsError=true", "-c", out / "abi_test.c", "PsiCoopAbiTest.lean"],
               cwd=SOURCE, env=env)
    verify.run([leanc, "-O2", "-o", "abi-test", "abi_test.c", "abi.o", "bits.o"], cwd=out, env=env)
    print(verify.run([out / "abi-test"]).strip(), flush=True)

    example = SOURCE / "examples"
    generation = bytes(range(16))
    epoch = out / "generation"
    epoch.write_bytes(generation)
    source = (example / "cooperative.sync").read_bytes()
    code = (example / "cooperative.psisync").read_bytes()
    ranks = (example / "cooperative.ranks").read_bytes()
    image, cert, prefs = (out / name for name in ("test.psi", "test.psicert", "preferences"))

    def issue(ref, program, proposal=ranks, gen=generation):
        return (b"PSICERT\x03" + proposal + b"\x02" + gen +
                bytes(v for b in ref for v in (1, b)) + b"\0" + program)

    verify.run([lean, "-DwarningAsError=true", "--run", "PsiProductionKernel.lean",
                "issue", "v2", epoch, example / "cooperative.sync", example / "cooperative.psisync",
                example / "cooperative.ranks", cert], cwd=SOURCE, env=env)
    evidence = cert.read_bytes()
    if evidence != issue(source, code):
        raise RuntimeError("v3 issuer changed")

    host = build_host(lean, leanc, out, env, generation, source)

    def expect(args, status, message):
        result = subprocess.run([host, *args], stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=15)
        if (result.returncode, result.stdout.strip()) != (status, message.encode()):
            raise RuntimeError(f"Unexpected cooperative result {result}, expected {status} {message}")

    def trial(schedule=(), signals=None, program=code, envelope=evidence):
        image.write_bytes(program)
        cert.write_bytes(envelope)
        prefs.write_bytes(bytes(schedule))
        args = ("single", image, cert, prefs)
        if signals is None:
            expect(args, 1, "rejected (cooperative execution)")
        else:
            expect(args, 0, f"completed (locks=0, signals={signals})")

    # Worker 1 publishes different signals on try success and failure.
    # Worker 2 competes for the same lock, including while 0 is suspended.
    for hints, expected in (
        ([], 4), ([1, 0, 0], 4), ([0, 1], 8), ([2, 1], 8),
        ([0, 0, 16], 20), ([0, 0, 16, 1], 24), ([0, 0, 16, 2, 2, 1], 24),
        ([0, 0, 2, 2, 2], 4),
    ):
        trial(hints, expected)
    for bad in ([3], [19], [32], [255], [0] * 1025):
        trial(bad)
    for bad in (b"", ranks, evidence[:-1], evidence + b"\0", issue(source, code, bytes(15)),
                issue(source, code, gen=bytes(16)), issue(source.rstrip(), code)):
        trial(envelope=bad)
    for data in (code[:-1], code + b"\0", code[:7] + b"\1" + code[8:],
                 code.replace(b"\xac\x04", b"\xac\x05")):
        trial(program=data, envelope=issue(source, data))
    expect(("single", image, out / "missing", prefs), 1, "rejected (file I/O)")
    for mode in ("multicore", "raw", "resume", "v1"):
        expect((mode, image, cert, prefs), 2,
               "usage: omega-psi-coop single IMAGE CERTIFICATE PREFERENCES")

    # A changed table must fail preflight even for an unused slot.
    altered = out / "changed.S"
    altered.write_text((SOURCE / "psi_coop_bits.S").read_text().replace(
        ".irp operand, 0xe0", ".irp operand, 0xe8"))
    verify.run(["cc", "-c", altered, "-o", out / "bits.o"])
    host = build_host(lean, leanc, out, env, generation, source)
    trial()
    verify.run(["cc", "-c", "psi_coop_bits.S", "-o", out / "bits.o"], cwd=SOURCE)

    # Keep the linked code intact but corrupt a return in a test adapter.
    # The verified scheduler must reject before committing the first lock.
    bad_adapter = out / "wrong-result.c"
    bad_adapter.write_text((SOURCE / "psi_coop_linux.c").read_text().replace(
        "lean_box_uint64(result)", "lean_box_uint64(result ^ 1)"))
    includes = leanc.parent.parent / "include"
    for adapter in (bad_adapter, SOURCE / "psi_coop_linux.c"):
        verify.run(["cc", "-O2", "-I", includes, "-c", adapter, "-o", out / "abi.o"])
        if adapter == bad_adapter:
            host = build_host(lean, leanc, out, env, generation, source)
            trial()

    # A correctly framed unsafe program, and a valid one-worker v3 tree.
    for ref, program in (
        (b"wait:1 return\nreturn\n", b"PSISYNC\x02\x02\x02\xad\x01\x06\0\x01\x06\0"),
        (b"return\n", b"PSISYNC\x02\x01\x01\x06\0"),
    ):
        host = build_host(lean, leanc, out, env, generation, ref)
        trial(program=program, envelope=issue(ref, program))

    # Maximum worker and tree counts. Exercise the last slot in each bank.
    ref = (b"acquire:15 release:15 " * 31 + b"complete:15 return\n") * 16
    program = b"PSISYNC\x02\x10" + (b"\x40" + b"\xaa\x0f\xab\x0f" * 31 + b"\xac\x0f\x06\0") * 16
    host = build_host(lean, leanc, out, env, generation, ref)
    trial(list(range(16)) * 64, 1 << 15, program, issue(ref, program))
    print("PSISYNC v4.1 cooperative scheduling, contention and admission checks passed.", flush=True)
