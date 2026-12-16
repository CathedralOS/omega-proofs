"""Negative tests for the ordinary CLI workload. Never run the guest.

Run from the proofs checkout with the same receiver environment as
--psi-workload. Pass OMEGA, RUST_OMEGA, IMAGE and the six MIR files in
the order used by psi_cli_mir.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys

from . import psi_cli_mir as mir
from . import psi_compiler as compiler


def refused(action, expected):
    try:
        action()
    except (RuntimeError, ValueError) as error:
        if expected in str(error):
            return
        raise
    raise RuntimeError(f"Expected refusal for {expected}")


def check(omega, binary, image, app, host, *crates):
    compiler.psi_cli_host.review_launch(omega)
    compiler.checked_file(binary, compiler.CLI_RELEASE)
    compiler.checked_file(image, compiler.CLI_IMAGE)
    lock, pin = compiler.receiver_authority(os.environ)
    rendered = mir.render(app, host, *crates)
    if rendered.encode() != mir.INPUT.read_bytes():
        raise RuntimeError("Incomplete Rust MIR reproduction")
    with TemporaryDirectory() as directory:
        folder = Path(directory).resolve()
        # These checks are part of the production entry, before launching
        # either the producer or the guest.
        for original, expected in ((binary, compiler.CLI_RELEASE), (image, compiler.CLI_IMAGE)):
            changed = folder / "changed"
            with original.open("rb") as src:
                changed.write_bytes(src.read(4096))
            refused(lambda: compiler.checked_file(changed, expected), "Unreviewed hosted CLI identity")
        alias = folder / "alias"
        alias.symlink_to(lock)
        for path, approval in (("", pin), (alias, pin), (lock, ""), (lock, pin[:-1])):
            env = {"OMEGA_HOST_PACKAGE_LOCK": str(path), "OMEGA_HOST_PACKAGE_LOCK_BLAKE3": approval}
            refused(lambda: compiler.receiver_authority(env), "independent receiver lock")
        # The extra functions do not change a single pinned body. Looking
        # only at the selected hashes would miss both new entry sites.
        for original, selected, call in (
                (app, mir.APPLICATION, "terminal_runtime::execute"),
                (host, mir.RUNTIME, "TerminalInstance::invoke")):
            changed = folder / "changed.mir"
            changed.write_text(original.read_text() + "\nfn extra() -> () {\n"
                               + "    bb0: {\n        _1 = " + call + "(move _2) -> bb1;\n"
                               + "    }\n    bb1: {\n        return;\n    }\n}\n")
            refused(lambda: list(mir.export(changed, selected)), "outside the reviewed MIR directory")
    print("Hosted CLI rejected two wrong files, four receiver configurations and two extra entry sites.")


if __name__ == "__main__":
    check(*(Path(p).resolve(strict=True) for p in sys.argv[1:]))
