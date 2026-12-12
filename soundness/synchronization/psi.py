"""Build just the trusted synchronization profile and exercise its real entry point."""
import os
from pathlib import Path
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
}


def invoke(lean, env, files, *, reject=False):
    report = verify.run(
        [lean, "-DwarningAsError=true", "--run", "PsiRun.lean", *files],
        cwd=SOURCE, env=env, expected=(1,) if reject else (0,),
    )
    if not report.startswith("rejected (" if reject else "completed "):
        raise RuntimeError(f"Unexpected execution result: {report}")
    return report.strip()


def exercise(lean, env, out):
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


def check(lean, check_theorems, args):
    if len(args) not in (0, 3):
        raise ValueError("Usage: verify_soundness.py --psi-sync [REFERENCE IMAGE RANKS]")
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
            print(invoke(lean, env, [Path(arg).resolve() for arg in args]))
        else:
            exercise(lean, env, out)
