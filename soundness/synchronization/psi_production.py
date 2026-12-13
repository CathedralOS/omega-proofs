"""Exercise the same production entry that the standalone host builds."""
from pathlib import Path

import verify
from . import psi, psi_extension, psi_nested

SOURCE = psi.SOURCE
MODULES = {
    "PsiCertificate": {"Psi.V3.certificate_injective": ("propext",),
                       "Psi.V3.loaded_exact": psi.CLASSICAL},
    **{module: {f"Psi.V3.{name}": psi.CLASSICAL for name in names} for module, names in {
        "PsiGate": ["start_exact", "issue_exact", "no_substitution", "start_safe"],
        "PsiClosure": ["origin", "execution_admitted", "reachable_iff", "stale_rejected",
                       "missing_rejected", "production_safe", "production_deadlock_free",
                       "run_safe", "run_iff"],
        "PsiEntry": ["request_exact"],
    }.items()},
}


def exercise(entry, env, out):
    epoch = out / "current.generation"
    epoch.write_bytes(bytes(range(16)))
    example = SOURCE / "examples"
    issued = {}

    def invoke(*args, expect="rejected (production admission)"):
        result = verify.run([*entry, *args], cwd=SOURCE, env=env,
                            expected=(1,) if expect.startswith("rejected") else (0,))
        if result.strip() != expect:
            raise RuntimeError(f"Unexpected production result {result!r} for {args}")

    done = "completed (certified Psi)"
    for selector, (fmt, name, suffix) in enumerate((
        ("v1", "two-workers", "psisync"), ("v2", "nested", "psisync"),
        ("saved", "saved", "psiterm"),
    ), start=1):
        source = example / f"{name}.sync"
        image = example / f"{name}.{suffix}"
        ranks = example / f"{name}.ranks"
        cert = out / f"{name}.psicert"
        inputs = (fmt, epoch, source, image)
        invoke("issue", *inputs, ranks, cert, expect="issued")
        # Pin every field, including the reference terminator and complete image.
        expected = (b"PSICERT\x03" + ranks.read_bytes() + bytes([selector]) + epoch.read_bytes()
                    + bytes(v for b in source.read_bytes() for v in (1, b))
                    + b"\x00" + image.read_bytes())
        if cert.read_bytes() != expected:
            raise RuntimeError(f"Certificate encoding changed for {fmt}")
        issued[fmt] = (inputs, cert)
        for policy in ("skip", "deliver"):
            invoke(policy, *inputs, cert, expect=done)
        invoke("deliver", *inputs, ranks)
        invoke("deliver", *inputs, out / "missing.psicert", expect="rejected (file I/O)")

    inputs, cert = issued["v2"]
    fmt, _, source, image = inputs
    invoke("issue", *inputs, example / "nested.ranks", cert, expect="rejected (file I/O)")
    for command in ("raw", "resume", "native", "provider", "step", "build"):
        invoke(command, *inputs, cert)
    invoke("deliver", "v1", epoch, source, image, cert)
    invoke("deliver", *inputs, issued["v1"][1])
    invoke("skip", *issued["saved"][0], cert)
    changed = out / "changed"
    original = cert.read_bytes()
    for data in (b"", original[:-1], original + b"\0", b"PSICERT\2" + original[8:],
                 original[:8] + bytes(15) + original[23:], original[:-1] + b"\1"):
        changed.write_bytes(data)
        invoke("skip", *inputs, changed)
    changed.write_bytes(bytes(15))
    invoke("issue", *inputs, changed, out / "invalid.psicert")
    if (out / "invalid.psicert").exists():
        raise RuntimeError("Invalid ranks produced an output file")
    changed.write_bytes(source.read_bytes().rstrip(b"\n"))
    invoke("skip", fmt, epoch, changed, image, cert)
    # The replacement is independently safe and uses identical ranks.
    # Stale evidence must still fail with both the new source and new image.
    alternative = out / "alternative.psisync"
    alternative.write_bytes(image.read_bytes().replace(b"\xae\x03", b"\xae\x04"))
    changed.write_bytes(source.read_bytes().replace(b"callback:3", b"callback:4"))
    alt = (fmt, epoch, changed, alternative)
    invoke("skip", *alt, cert)
    invoke("issue", *alt, example / "nested.ranks", out / "new.psicert", expect="issued")
    invoke("skip", *alt, out / "new.psicert", expect=done)
    # Exercise all sixteen workers, with sixty-four nodes in each tree.
    limit = out / "limit.psisync"
    limit.write_bytes(b"PSISYNC\x02\x10" + (b"\x40" + b"\xac\x0f" * 63 + b"\x06\0") * 16)
    changed.write_bytes((b"complete:15 " * 63 + b"return\n") * 16)
    large = (fmt, epoch, changed, limit)
    invoke("issue", *large, example / "nested.ranks", out / "limit.psicert", expect="issued")
    invoke("deliver", *large, out / "limit.psicert", expect=done)
    epoch.write_bytes(bytes(16))
    for args, old in issued.values():
        invoke("deliver", *args, old)
    epoch.write_bytes(bytes(15))
    invoke("issue", *inputs, example / "nested.ranks", out / "short.psicert")
    print("PSISYNC v3 production admission, identity and rejection checks passed.", flush=True)


def check(lean, check_theorems, args, *, build=False):
    if (build and len(args) != 1) or (not build and args):
        raise ValueError("Use --psi-production or --psi-build-production NEW-EXECUTABLE")
    modules = {**psi.MODULES, **psi_nested.MODULES, **MODULES}
    with psi_extension.checked_host(lean, check_theorems, modules, "PsiProductionKernel",
                                    build=build) as (out, env, entry):
        exercise(entry, env, out)
        if build:
            psi_extension.publish(entry[0], Path(args[0]))
