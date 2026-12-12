"""Build just the trusted synchronization profile and exercise its real entry point."""
import os
from pathlib import Path
import shutil
import tempfile

import verify


SOURCE = Path(__file__).resolve().parent
CLASSICAL = ("propext", "Classical.choice", "Quot.sound")
MODULES = {
    "Workers": {
        "Workers.preservation": CLASSICAL,
        "Workers.blocked_acquisition": CLASSICAL,
        "Workers.deadlock_free": CLASSICAL,
        "Workers.progress": CLASSICAL,
    },
    "PsiCore": {},
    "PsiImage": {"Psi.roundtrip": CLASSICAL, "Psi.validated": ("propext",)},
    "PsiRefinement": {"Psi.safe": CLASSICAL, "Psi.progress": CLASSICAL},
    "PsiRuntime": {"Psi.completes": CLASSICAL},
    "PsiAdmission": {
        "Psi.omega_deadlock_free": CLASSICAL,
        "Psi.omega_completes": CLASSICAL,
        "Psi.launch_iff": CLASSICAL,
        "Psi.launch_exact": CLASSICAL,
    },
    "PsiBoundary": {"Psi.runBytes_sound": CLASSICAL},
    "PsiProduction": {
        "Psi.flag_agreement": CLASSICAL,
        "Psi.production_refines": CLASSICAL,
        "Psi.production_complete": CLASSICAL,
    },
    "PsiSaved": {
        "Psi.saved_exact": CLASSICAL,
        "Psi.saved_refines": CLASSICAL,
        "Psi.receipt_sound": CLASSICAL,
    },
    "PsiPublish": {"Psi.publish_exact": CLASSICAL},
}


def invoke(lean, env, files, *, reject=False, mode="sync"):
    entry, prefix = {
        "sync": ("PsiRun.lean", "completed "),
        "saved": ("PsiSavedRun.lean", "validated " if len(files) == 3 else "completed "),
        "publish": ("PsiPublishRun.lean", "published "),
    }[mode]
    report = verify.run(
        [lean, "-DwarningAsError=true", "--run", entry, *files],
        cwd=SOURCE, env=env, expected=(1,) if reject else (0,),
    )
    if not report.startswith("rejected (" if reject else prefix):
        raise RuntimeError(f"Unexpected execution result: {report}")
    return report.strip()


def exercise(lean, env, out, runner=None):
    example = SOURCE / "examples" / "two-workers"
    files = [example.with_suffix(ext) for ext in (".sync", ".psisync", ".ranks")]
    source, image, ranks = (f.read_bytes() for f in files)
    if invoke(lean, env, files) != "completed 2 worker(s)":
        raise RuntimeError("The two-worker example did not finish")
    inputs = [out / f.name for f in files]

    def trial(text=source, code=image, cert=ranks, *, reject=True):
        for path, data in zip(inputs, (text, code, cert)):
            path.write_bytes(data)
        invoke(lean, env, inputs, reject=reject)

    # Keep the ranked target valid while changing the requested program.
    trial(text=source.splitlines()[0] + b"\n")
    trial(text=source.replace(b"acquire:1", b"try:1"))
    trial(cert=bytes(15))
    trial(cert=ranks[:-1])
    trial(code=image[:-1])
    trial(code=image + b"\0")
    trial(code=b"PSITERM\0" + image[8:])
    trial(code=image[:10] + bytes([176]) + image[11:])
    # Corresponding reference and executable, no opportunity to reject
    # solely because translation changed the code.
    trial(b"acquire:1 return", b"PSISYNC\x01\x01\x02\xaa\x01\x06\0")
    trial(b"wait:1 return", b"PSISYNC\x01\x01\x02\xad\x01\x06\0")
    trial(b"return\n", b"PSISYNC\x01\x01\x01\x06\0", reject=False)
    # Maximum legal lengths, including the last worker and final return.
    trial((b"complete:15 " * 63 + b"return\n") * 16,
          b"PSISYNC\x01\x10" + (b"\x40" + b"\xac\x0f" * 63 + b"\x06\0") * 16,
          reject=False)
    print("PSISYNC v1 execution and rejection checks passed.", flush=True)

    saved = SOURCE / "examples" / "saved"
    files = [saved.with_suffix(ext) for ext in (".sync", ".psiterm", ".ranks")]
    if invoke(lean, env, files, mode="saved") != "validated 4 saved operations":
        raise RuntimeError("Ordinary saved Psi admission failed")
    source, image, ranks = (f.read_bytes() for f in files)
    compact = out / "compact.psisync"
    published = out / "published.psiterm"
    compact.write_bytes(b"PSISYNC\x01\x01\x05\xaa\x01\xab\x01\xac\x02\xad\x02\x06\0")
    invoke(lean, env, [files[0], compact, files[2], published], mode="publish")
    if published.read_bytes() != image:
        raise RuntimeError("The validated publisher diverged from the ordinary encoder")
    # Returning success with the wrong observations must not pass.
    if cat := shutil.which("cat"):
        report = invoke(lean, env, [*files, cat], mode="saved", reject=True)
        if report != "rejected (interpreter exit or trace mismatch)":
            raise RuntimeError("Trace mismatch did not reach the receipt check")
    if runner:
        invoke(lean, env, [files[0], published, files[2], runner], mode="saved")
    compact.write_bytes(compact.read_bytes() + b"\0")
    refused = out / "refused.psiterm"
    invoke(lean, env, [files[0], compact, files[2], refused], mode="publish", reject=True)
    if refused.exists():
        raise RuntimeError("Rejected input produced an output")
    # Exercise the maximum 2,362-byte image with a nested acquisition,
    # signal 15 and repeated publication. Both resources must be released.
    full = out / "full.sync"
    full.write_bytes(b"acquire:1 acquire:2 release:2 release:1 " +
                     b"complete:15 " * 58 + b"wait:15 return\n")
    compact.write_bytes(b"PSISYNC\x01\x01\x40\xaa\x01\xaa\x02\xab\x02\xab\x01" +
                        b"\xac\x0f" * 58 + b"\xad\x0f\x06\0")
    target = out / "full.psiterm"
    invoke(lean, env, [full, compact, files[2], target], mode="publish")
    if target.stat().st_size != 2362:
        raise RuntimeError("Wrong size at the saved profile limit")
    if runner:
        invoke(lean, env, [full, target, files[2], runner], mode="saved")
        print("Ordinary interpreter traces match for 4 and 63 operations.", flush=True)
    inputs = [out / f.name for f in files]

    def invalid(text=source, code=image, cert=ranks):
        for path, data in zip(inputs, (text, code, cert)):
            path.write_bytes(data)
        # If admission regresses the missing runner would cause an IO error.
        invoke(lean, env, [*inputs, out / "must-not-run"], reject=True, mode="saved")

    invalid(text=source * 2)
    invalid(text=source.replace(b"complete:2 wait:2", b"complete:3 wait:3"))
    invalid(cert=ranks[:-1])
    invalid(code=image[:-1])
    invalid(code=image + b"\0")
    # Vocabulary, entry, count, opcode, operand, padding and terminator.
    for offset in (10, 13, 77, 91, 92, 100, 225):
        altered = bytearray(image)
        altered[offset] ^= 1
        invalid(code=altered)
    # Even a byte-perfect translation of a stranded wait is refused.
    altered = bytearray(image)
    altered[164] = 3
    invalid(text=source.replace(b"complete:2", b"complete:3"), code=altered)
    print("PSITERM admission and rejection checks passed.", flush=True)


def check(lean, check_theorems, args, *, mode="sync"):
    if mode == "publish" and len(args) != 4:
        raise ValueError("Usage: verify_soundness.py --psi-publish REFERENCE PSISYNC RANKS NEW-PSITERM")
    if mode == "saved" and len(args) not in (3, 4):
        raise ValueError("Usage: verify_soundness.py --psi-saved REFERENCE IMAGE RANKS [INTERPRETER]")
    runner = None
    if mode == "sync" and len(args) == 2 and args[0] == "--interpreter":
        runner, args = Path(args[1]).resolve(), []
    if mode == "sync" and len(args) not in (0, 3):
        raise ValueError("Usage: verify_soundness.py --psi-sync [REFERENCE IMAGE RANKS | --interpreter PATH]")
    with tempfile.TemporaryDirectory(prefix="omega-psi-sync-") as tmp:
        out = Path(tmp)
        env = {**os.environ, "LEAN_PATH": tmp}
        for module, expectations in MODULES.items():
            report = verify.run(
                [lean, "-DwarningAsError=true", "-o", out / f"{module}.olean", f"{module}.lean"],
                cwd=SOURCE, env=env,
            )
            check_theorems(report, {f"Omega.Synchronization.{k}": v for k, v in expectations.items()})
        if args:
            print(invoke(lean, env, [Path(arg).resolve() for arg in args], mode=mode))
        else:
            exercise(lean, env, out, runner)
