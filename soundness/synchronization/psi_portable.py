"""Run the restricted Rust artifact reader on the tracked compiler corpus."""
from pathlib import Path

import verify
from . import psi_extension

SOURCE = psi_extension.SOURCE
Q = ("propext", "Quot.sound")
C = ("propext", "Classical.choice", "Quot.sound")
MODULES = {
    "PsiPortableCalls": {
        "Psi.Portable.progress": Q,
        "Psi.Portable.terminates": Q,
        "Psi.Portable.execute_complete": Q,
    },
    "PsiPortable": {},
    "PsiPortableAdmission": {
        "Psi.Portable.admit_exact": C,
        "Psi.Portable.portable_safe": C,
        "Psi.Portable.mandatory_admission": C,
    },
}


def exercise(entry, env, out, compiler):
    providers = compiler / "tests/fixtures/providers/pass/source_provider_choices"
    calls = compiler / "tests/fixtures/calls/run/scalar_contract_route_exit"

    def trial(ref, image, expected="rejected (unsupported artifact)"):
        report = verify.run([*entry, ref, image], cwd=SOURCE, env=env,
                            expected=(0,) if expected == "completed" else (1,))
        if report.strip() != expected:
            raise RuntimeError(f"Unexpected portable unit execution result: {report}")

    simple = SOURCE / "examples" / "unreached_default.calls"
    helper = SOURCE / "examples" / "unreached_helper.calls"
    trial(simple, providers / "unreached_default.psi", "completed")
    trial(helper, providers / "unreached_helper.psi", "completed")
    for name in ("missing", "foreign_default", "reached_default", "override"):
        trial(simple, providers / f"{name}.psi")
    for name in ("linux_x86_64", "linux_x86_64.pre_namespace"):
        trial(simple, calls / f"{name}.psi")
    trial(simple, providers / "unreached_helper.psi", "rejected (reference)")
    trial(helper, providers / "unreached_default.psi", "rejected (reference)")
    # Corrupt the envelope, format, selected entry and CallUnit row.
    original = (providers / "unreached_helper.psi").read_bytes()
    corrupt = out / "invalid.psi"
    # The fixture contains two representations of this call. Each must
    # agree with the other, and the resulting graph must be certified.
    targets = (5329, 5918)
    if any(original[i] != 3 for i in targets):
        raise RuntimeError("The helper fixture call layout changed")
    for offset in (0, 8, 10, 43, 45, 49, 5917, *targets, 5955):
        data = bytearray(original)
        data[offset] ^= 1
        corrupt.write_bytes(data)
        trial(helper, corrupt)
    reference = out / "edited.calls"
    for target, result in ((1, "rejected (call graph)"), (2, "completed")):
        data = bytearray(original)
        for offset in targets:
            data[offset] = target
        corrupt.write_bytes(data)
        reference.write_bytes(helper.read_bytes().replace(b"call:3", f"call:{target}".encode()))
        trial(reference, corrupt, result)
    for data in (original[:-1], original + b"\0"):
        corrupt.write_bytes(data)
        trial(helper, corrupt)
    print("Rust PSIART unit profile admitted two fixtures and rejected six.", flush=True)


def check(lean, check_theorems, args, *, build=False):
    if len(args) != 2:
        raise ValueError("Use --psi-portable REFERENCE IMAGE or --psi-build-portable OMEGA NEW-EXECUTABLE")
    with psi_extension.checked_host(lean, check_theorems, MODULES, "PsiPortableKernel",
                                    build=build) as (out, env, entry):
        if build:
            exercise(entry, env, out, Path(args[0]).resolve())
            psi_extension.publish(entry[0], Path(args[1]))
        else:
            print(verify.run([*entry, *(Path(a).resolve() for a in args)], cwd=SOURCE, env=env).strip())
