"""Build the checked source compiler and measure its actual acceptance."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re

import verify
from . import psi, psi_extension, psi_native, psi_nested, psi_production

SOURCE = psi.SOURCE
MODULES = {
    "PsiCompilerSource": {"source_exact": psi.CLASSICAL},
    "PsiCompilerLower": {"source_safe": ("propext", "Quot.sound"),
                         "forward": psi.CLASSICAL, "backward": psi.CLASSICAL,
                         "runtime_refines": psi.CLASSICAL},
    "PsiCompilerGate": dict.fromkeys(
        ("elaborated", "compile_exact", "load_exact", "no_substitution"), psi.CLASSICAL),
    "PsiCompilerSafety": dict.fromkeys(
        ("compilation_admitted", "executable_iff", "run_iff", "execution_refines",
         "omega_deadlock_free", "run_safe"), psi.CLASSICAL),
}
MODULES = {module: {f"Compiler.{name}": axioms for name, axioms in checks.items()}
           for module, checks in MODULES.items()}
TARGETS = {
    "PsiCompatibility": {f"Compiler.Compatibility.{name}": psi.CLASSICAL for name in (
        "absence_iff", "unsupported", "append_iff", "no_witness",
    )},
    "PsiCompilerTargets": {f"Compiler.{name}": psi.CLASSICAL for name in (
        "ordinary_exact", "target_exclusion", "file_isolation",
    )},
}


def check_boundary():
    pinned = {"PsiCompilerSource.lean", "PsiCompilerKernel.lean", "PsiCompilerTargetsCheck.lean"}
    for line in (SOURCE / "PSISYNC-V6.sha256").read_text().splitlines():
        digest, name = line.split()
        if name not in pinned or hashlib.sha256((SOURCE / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Review v6 source, audit or IO boundary: {name}")
        pinned.remove(name)
    if pinned:
        raise RuntimeError(f"Unreviewed v6 trust entries: {sorted(pinned)}")
    for module in (*MODULES, *TARGETS):
        source = (SOURCE / f"{module}.lean").read_text()
        if any(token in source for token in ("@[extern", "implemented_by", "unsafe def", "sorry")):
            raise RuntimeError(f"Review foreign code or proof escape in {module}")


def exercise(entry, env, out, omega=None):
    source, epoch, file, proposal = (out / name for name in
                                    ("main.omg", "generation", "application.v6", "proposal"))
    generation = bytes(range(16))
    epoch.write_bytes(generation)
    sample = (SOURCE / "examples" / "local_boolean.omg").read_bytes()
    source.write_bytes(sample)
    code = b"PSISYNC\x01\x01\x03\xac\x01\xad\x01\x06\0"
    proposal.write_bytes(code)

    def call(action, path=file, *args, ok=True, io=False):
        message = {"compile": "compiled", "run": "completed"}[action]
        expected = f"{message} (certified Omega source)" if ok else (
            "rejected (file I/O)" if io else "rejected (Omega synchronization contract)")
        response = verify.run([*entry, action, epoch, source, path, *args], cwd=SOURCE, env=env,
                              expected=(0,) if ok else (1,)).strip()
        if response != expected:
            raise RuntimeError(f"Unexpected v6 {action} result {response!r}")

    call("compile")
    call("run")
    valid = file.read_bytes()
    second = out / "validated.v6"
    call("compile", second, proposal)
    if second.read_bytes() != valid or not valid.endswith(code):
        raise RuntimeError("The independently supplied worker must survive publication exactly")
    call("compile", ok=False, io=True)
    call("run", out / "missing", ok=False, io=True)
    for changed in (b"", code, valid[:-1], valid + b"\0", valid[8:],
                    valid[:8] + bytes([valid[8] ^ 1]) + valid[9:],
                    valid[:-5] + bytes([2]) + valid[-4:]):
        file.write_bytes(changed)
        call("run", ok=False)
    file.write_bytes(valid)
    epoch.write_bytes(bytes(16))
    call("run", ok=False)
    epoch.write_bytes(generation)
    refused = out / "refused"
    for bad in (code[:-1], code + b"\0", code.replace(b"\xac\1", b"\xac\2"),
                b"PSISYNC\1\1\2\xac\1\6\0", b"PSISYNC\1\1\1\6\0", valid):
        proposal.write_bytes(bad)
        call("compile", refused, proposal, ok=False)
    # No accepted program may be smuggled through a valid prefix.
    for bad in (sample + b"machine extra() {}\n", sample + b"\xff", sample + b"/*",
                sample.replace(b"true);", b"false);"), sample.replace(b"Publish", b"Receive"),
                sample.replace(b"load(Receive)", b"load(NoOrdering)"),
                sample.replace(b"done()", b"bad()", 1), sample.replace(b"@cell", b"@other"),
                sample.replace(b"publish(@cell, true);", b""),
                sample.replace(b"publish(@cell, true);", b"publish(@cell, true);" * 63)):
        source.write_bytes(bad)
        call("compile", refused, ok=False)
    if refused.exists():
        raise RuntimeError("A rejected compilation created output")
    source.write_bytes(sample + b"// same lowering, different source\n")
    call("run", ok=False)
    call("compile", out / "equivalent.v6")
    multiple = sample.replace(b"publish(@cell, true);",
                              b"cell.value.store(true, Publish); publish(@cell, true);")
    source.write_bytes(multiple)
    call("compile", out / "multiple.v6")
    call("run", out / "multiple.v6")
    source.write_bytes(sample.replace(b"publish(@cell, true);", b"publish(@cell, true);" * 61))
    call("compile", out / "limit.v6")
    call("run", out / "limit.v6")
    print("V6 source, translation, admission, identity and execution checks passed.", flush=True)
    if omega is not None:
        measure(entry, env, out, omega, epoch)


def measure(entry, env, out, omega, epoch):
    register = json.loads((SOURCE / "PSISYNC-V6.json").read_text())
    vocabulary = (omega / "source/subsystems/compiler/psi/psi.omg").read_text()
    names = set(re.findall(r"^public const OP_((?:LOCK_|SIGNAL_|IRQ_|TASK_|ACT_|ATOMIC_|SYNC_)[A-Z_]+|PARK):",
                           vocabulary, re.MULTILINE))
    if names != set(register["operations"]):
        raise RuntimeError(f"Review synchronization vocabulary: {names ^ set(register['operations'])}")
    routes = register["routes"]
    trust = register["trusted"]
    if len(trust) != 8 or len(set(trust)) != len(trust):
        raise RuntimeError("Review v6 trust register changes")
    restricted = list(register["operations"].values()).count("restricted")
    print(f"V6 coverage among {len(names)} reviewed Psi tags: "
          f"{list(register['operations'].values()).count('full')} full, "
          f"{restricted} restricted ({100 * restricted/len(names):.2f}%). "
          f"Outside v6: {list(routes.values()).count('outside')}/{len(routes)} reviewed route families. "
          f"Trusted component groups: {len(trust)}.", flush=True)
    for corpus in ("programs", "spec", "application"):
        root = omega / ("source" if corpus == "application" else "samples") / corpus
        files = sorted(path for path in root.rglob("main.omg")
                       if corpus != "application" or "tests" not in path.relative_to(root).parts)
        if not files:
            raise RuntimeError(f"Missing {corpus} corpus")
        manifest = out / f"{corpus}.files"
        manifest.write_text("".join(f"{path}\n" for path in files))
        report = verify.run([*entry, "measure", epoch, manifest], cwd=SOURCE, env=env)
        admitted = [Path(line).relative_to(omega).as_posix() for line in report.splitlines()]
        print(f"V6 {root.relative_to(omega)}: {len(admitted)}/{len(files)} certified "
              f"({100 * len(admitted)/len(files):.2f}%).", flush=True)
        if admitted != register["certified"][corpus]:
            raise RuntimeError(f"Review v6 admission changes for {corpus}: {admitted}")


def check(lean, check_theorems, args, *, build=False):
    if len(args) != (2 if build else 1):
        raise ValueError("Use --psi-compiler OMEGA or --psi-build-compiler OMEGA NEW-HOST")
    psi_native.check_baseline()
    check_boundary()
    modules = {**psi.MODULES, **psi_nested.MODULES, **psi_production.MODULES, **MODULES}
    with psi_extension.checked_host(lean, check_theorems, modules, "PsiCompilerKernel",
                                    build=build) as (out, env, entry):
        exercise(entry, env, out, Path(args[0]).resolve())
        if build:
            psi_extension.publish(entry[0], Path(args[1]))


def check_reports(lean, check_theorems, args):
    """Replay complete projection lines from existing CLI reports without compiling guest code."""
    if not args:
        raise ValueError("Usage: --psi-reports REPORT ...")
    modules = {"PsiCompatibility": TARGETS["PsiCompatibility"]}
    with psi_extension.checked_host(lean, check_theorems, modules, "PsiCompatibilityCheck") as (
            out, env, entry):
        manifests = []
        names = []
        for name in args:
            lines = [line for line in Path(name).read_text().splitlines() if line.startswith("psisync-")]
            if not lines:
                raise ValueError(f"No synchronization projection in {name}")
            manifests.extend(lines)
            names.extend([name] * len(lines))
        rows = out / "reports"
        rows.write_text("\n".join(manifests) + "\n")
        groups = verify.run([*entry, rows], cwd=SOURCE, env=env).splitlines()
        for name, group in zip(names, groups, strict=True):
            print(f"{name} {group}")


def compatibility(lean, env, out, omega):
    """Cross-check the independent summary and group source failures without granting authority."""
    entry = [lean, "-DwarningAsError=true", "--run", "PsiCompatibilityCheck.lean"]
    path = out / "compatibility.tsv"
    clean = "psisync-v6.1 report rows=2 obligations=0 first_row=0 first_tag=0 map=0000"
    mixed = "psisync-v6.1 report rows=3 obligations=2 first_row=2 first_tag=71 map=0047ff"
    path.write_text(clean + "\n" + mixed + "\n")
    result = verify.run([*entry, path], cwd=SOURCE, env=env)
    if result.splitlines() != ["no-projected-effects", "obligation-71"]:
        raise RuntimeError(f"Unexpected compatibility results: {result}")
    for invalid in ("", clean[:-2], clean + "00", clean[:-1] + "x", clean[:-2] + "ff",
                    mixed.replace("first_tag=71", "first_tag=0"), mixed.replace("rows=3", "rows=2")):
        path.write_text(invalid + "\n")
        error = verify.run([*entry, path], cwd=SOURCE, env=env, expected=(1,))
        if "Incomplete or inconsistent report" not in error and "Empty compatibility input" not in error:
            raise RuntimeError(f"Unexpected compatibility failure: {error}")
    if omega is None:
        return
    register = json.loads((SOURCE / "PSISYNC-V6.json").read_text())
    for corpus, certified in register["certified"].items():
        manifest = out / f"{corpus}.files"
        sources = manifest.read_text().splitlines()
        result = verify.run([lean, "-DwarningAsError=true", "--run",
                             "PsiCompatibilitySources.lean", manifest], cwd=SOURCE, env=env)
        groups = result.splitlines()
        accepted = [Path(name).relative_to(omega).as_posix()
                    for name, group in zip(sources, groups, strict=True) if group == "certified-v6"]
        if accepted != certified:
            raise RuntimeError(f"Diagnostic mismatch for {corpus}: {accepted}")
        print(f"V6.1 {corpus} source groups: {dict(Counter(groups).most_common())}", flush=True)

    if binary := os.environ.get("PSISYNC_OMEGA_BIN"):
        ordinary_reports(Path(binary).resolve(), entry, env, out, omega)


def ordinary_reports(binary, entry, env, out, omega):
    """Exercise the actual compiler, decode its saved bytes and check both projections in Lean."""
    src = omega / "samples/spec/language/atomic_boolean_store/main.omg"
    saved = out / "published.psi"
    report = out / "ordinary.txt"
    verify.run([binary, "--emit-psi", saved, "--report-file", report, src], cwd=omega)

    def extract(text):
        lines = [line.partition(" scope=")[0] for line in text.splitlines()
                 if line.startswith("psisync-v6.1 report ")]
        if len(lines) != 1:
            raise RuntimeError("Expected one ordinary synchronization projection")
        return lines[0]

    def inspect(path):
        return extract(verify.run([binary, "psi", "inspect", "--artifact", path], cwd=omega))

    fresh = extract(report.read_text())
    reopened = inspect(saved)
    if fresh != reopened:
        raise RuntimeError("Ordinary Psi changed synchronization projection across publication")
    effects = [tag for tag in bytes.fromhex(fresh.partition(" map=")[2]) if tag]
    if sorted(effects) != [71, 72, 76]:
        raise RuntimeError(f"Review emitted Boolean effects: {effects}")
    pure = omega / "samples/spec/build/program_launch_grant/valid/main.omg"
    pure_image = out / "pure.psi"
    pure_report = out / "pure.txt"
    verify.run([binary, "--emit-psi", pure_image, "--report-file", pure_report, pure], cwd=omega)
    pure_rows = extract(pure_report.read_text())
    if pure_rows != inspect(pure_image):
        raise RuntimeError("Ordinary Psi changed the pure projection across publication")
    cases = omega / "tests/fixtures/providers/pass/source_provider_choices"
    paths = sorted(cases.glob("*.psi"))
    if len(paths) != 6:
        raise RuntimeError("Review the saved provider inventory")
    rows = out / "published.rows"
    rows.write_text("\n".join([pure_rows, fresh, reopened, *(inspect(p) for p in paths)]) + "\n")
    groups = verify.run([*entry, rows], cwd=SOURCE, env=env).splitlines()
    expected = ["no-projected-effects"] + [f"obligation-{effects[0]}"] * 2 + [
        "no-projected-effects" if p.name in {"unreached_default.psi", "unreached_helper.psi"}
        else "obligation-38" for p in paths]
    if groups != expected:
        raise RuntimeError(f"Ordinary projection mismatch: {groups}")
    print("V6.1 ordinary publication, reloading and six provider projections passed.", flush=True)


def target_controls(lean, env, out, omega):
    """The old protocol scan and the target scan have independent inclusive bounds."""
    root = out / "altered-target"
    base = Path("source/subsystems/compiler")
    pipeline = base / "psi-to-native/pipeline"
    emit = pipeline / "03_emit/05_machine-program-to-verified-image"
    evidence = base / "psi/progress_evidence.omg"
    library = Path("source/library/core/concurrency")
    x64, arm = emit / "emit.omg", emit / "emit_arm64.omg"
    controls = [
        (path, "target_publishable", "publishable", i)
        for path, i in ((x64, 1), (arm, 1), (arm, 2))
    ] + [
        (base / "psi-to-native/driver/driver.omg", "1 -> |x64|::emit_x64_with_ready_plan",
         "1 -> |x64|::emit_x64_append_plan", 1),
        (pipeline / "00_admit/00_published-psi-to-target-program/admit.omg",
         "target_publishable", "publishable", 1),
        (emit / "wasm/lower_wasm.omg", "!|evidence|::target_rows(ir)", "false", 1),
        (evidence, "ordinary(ir, ir.inst_count)", "true", 1),
        (evidence, "ir.insts[i].op <= |psi|::OP_LOCK_TRY", "ir.insts[i].op < |psi|::OP_LOCK_TRY", 1),
        (evidence, "target_rows(ir) && publishable", "target_rows(ir) || publishable", 1),
        (base / "psi/psi.omg", "OP_SIGNAL_WAIT: u8 = 173", "OP_SIGNAL_WAIT: u8 = 178", 1),
        (library / "atomic.omg", "FenceOrdering);", "FenceOrdering) {}", 1),
        (library / "fence_ordering.omg", "case Receive;", "case Relaxed;", 1),
    ]
    originals = {path: (omega / path).read_text() for path, *_ in controls}
    for path, text in originals.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(text)
    for path, old, new, index in controls:
        original = originals[path]
        parts = original.split(old)
        if len(parts) != (3 if path == arm else 2):
            raise RuntimeError(f"Unexpected guard multiplicity in {path}")
        (root / path).write_text(old.join(parts[:index]) + new + old.join(parts[index:]))
        report = verify.run([lean, "-DwarningAsError=true", "--run", "PsiCompilerTargetsCheck.lean",
                             root], cwd=SOURCE, env=env, expected=(1,))
        (root / path).write_text(original)
        if "Changed target guard" not in report:
            raise RuntimeError(f"Unexpected compiler guard diagnostic: {report}")
    print(f"Rejected {len(controls)} altered target gates and declarations.", flush=True)
