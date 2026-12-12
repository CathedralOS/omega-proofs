"""Release checks and independent host for the version 2 tree format."""
from pathlib import Path

import verify
from . import psi, psi_extension

SOURCE = psi.SOURCE
C = psi.CLASSICAL
Q = ("propext", "Quot.sound")
P = ("propext",)
MODULES = {
    "PsiNested": {},
    "PsiNestedImage": {"roundtrip": Q, "decode_exact": Q},
    "PsiNestedOwnership": {
        "Ownership.entry_exact": P, "Ownership.return_exact": P,
        "Ownership.exclusive": C, "Ownership.no_unlock": C,
    },
    "PsiNestedSafety": {
        "preservation": C, "try_ownership": C, "deadlock_free": C,
        "progress": C, "no_blocked_frames": C,
    },
    "PsiNestedWitness": {"both_outcomes": P},
    "PsiNestedRuntime": {"scheduler_terminates": C, "completes": C},
    "PsiNestedAdmission": {"admit_exact": C, "mandatory_admission": C, "omega_nested_deadlock_free": C},
    "PsiNestedConservative": {
        "conservative_shape": Q, "conservative_check": C, "conservative_step": C,
        "conservative_finish": P, "version_separation": P,
    },
}
MODULES = {module: {f"Psi.Nested.{k}": v for k, v in theorems.items()}
           for module, theorems in MODULES.items()}


def exercise(entry, env, out):
    files = [out / f"nested.{ext}" for ext in ("sync", "psisync", "ranks")]
    text, image, cert = ((SOURCE / "examples" / path.name).read_bytes() for path in files)

    def trial(source=text, code=image, ranks=cert, *, workers=0, policy="deliver"):
        for path, data in zip(files, (source, code, ranks)):
            path.write_bytes(data)
        report = verify.run([*entry, policy, *files], cwd=SOURCE, env=env,
                            expected=(0,) if workers else (1,))
        expected = f"completed {workers} worker(s)" if workers else "rejected ("
        if not report.startswith(expected):
            raise RuntimeError(f"Unexpected nested execution result: {report}")

    trial(workers=2)
    trial(workers=2, policy="skip")
    trial(ranks=bytes(15), policy="skip")  # Delivery is still possible at admission.
    trial(code=image[:7] + b"\x01" + image[8:])
    trial(code=image + b"\0")
    trial(code=image[:-1])
    trial(code=image[:9] + b"\x0b" + image[10:])
    trial(source=text.replace(b"callback:3", b"callback:4"))
    trial(code=image[:13] + b"\x04" + image[14:])
    trial(ranks=cert[:-1])
    trial(source=text.replace(b"try:2", b"spin:2"))

    # Matching reference and binary. Safety must be checked independently of
    # decoder correctness, including arms the first-enabled driver misses.
    tags = {"return": 6, "acquire": 170, "release": 171, "complete": 172, "wait": 173,
            "callback": 174, "irq": 175, "try": 176}

    def worker(line, *, valid=False):
        row = bytearray()
        for token in line.split():
            name, _, arg = token.partition(":")
            row.extend((tags[name], int(arg or 0)))
        code = b"PSISYNC\x02\x01" + bytes([len(row) // 2]) + row
        trial(source=line.encode(), code=code, workers=int(valid))

    worker("try:1 release:1 return return", valid=True)
    worker("try:1 return return")  # Success leaks.
    worker("try:1 release:1 return release:1 return")  # Failure never acquired.
    worker("try:1 release:1 return")  # Missing arm.
    worker("acquire:1 callback:2 acquire:1 release:1 return release:1 return")
    worker("acquire:1 callback:2 release:1 return release:1 return")
    worker("callback:3 acquire:1 return return")
    worker("callback:3 callback:4 complete:1 return return return", valid=True)
    worker("irq:1 acquire:2 release:2 return return")
    worker("acquire:1 irq:1 acquire:1 release:1 return release:1 return")
    worker("acquire:2 irq:1 acquire:1 release:1 return release:2 return")
    worker("try:1 irq:1 acquire:1 release:1 return release:1 return return")
    worker("irq:1 acquire:1 irq:2 acquire:2 release:2 return release:1 return return", valid=True)
    worker("complete:1 " * 63 + "return", valid=True)
    worker("complete:1 " * 64 + "return")
    print("PSISYNC v2 admission, both IRQ policies and negative controls passed.", flush=True)


def check(lean, check_theorems, args, *, build=False):
    if (build and len(args) != 1) or (not build and len(args) not in (0, 4)):
        raise ValueError("Use --psi-nested [deliver|skip REFERENCE IMAGE RANKS] "
                         "or --psi-build-nested NEW-EXECUTABLE")
    dependencies = {m: psi.MODULES[m] for m in ("Workers", "PsiCore", "PsiImage")}
    with psi_extension.checked_host(lean, check_theorems, {**dependencies, **MODULES},
                                    "PsiNestedKernel", build=build) as (out, env, entry):
        if build or not args:
            exercise(entry, env, out)
            if build:
                psi_extension.publish(entry[0], Path(args[0]))
        else:
            print(verify.run([*entry, args[0], *(Path(a).resolve() for a in args[1:])],
                             cwd=SOURCE, env=env).strip())
