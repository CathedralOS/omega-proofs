"""Exercise the full CLI source review on independent copies of the reviewed files.

Run from the proofs checkout with python3 -B -m soundness.synchronization.psi_cli_host_test OMEGA.
"""
from pathlib import Path
import shutil
import sys
import tempfile

from . import psi_cli_host as host


def test_inputs(omega):
    host.review(omega, omega / "source/library", hosted=True)
    before = host.entries(host.pinned("PSISYNC-MANDATORY.sha256", host.BASELINE),
                          host.pinned("PSISYNC-CLI-HOST.tsv", host.INVENTORY))
    current, retired = host.receiver_inputs(before)
    with tempfile.TemporaryDirectory(prefix="cli-inventory-") as folder:
        root = Path(folder).resolve()
        for name in current:
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(omega / name, root / name)

        def check():
            return host.review(root, root / "source/library", hosted=True)

        def refused(reason):
            try:
                check()
            except RuntimeError as error:
                if reason in str(error):
                    return
                raise
            raise RuntimeError(f"Expected refusal for {reason}")

        check()
        for name in current:
            path = root / name
            data = path.read_bytes()
            path.write_bytes(data[:-1] + bytes([data[-1] ^ 1]) if data else b"x")
            refused("changed=1 unavailable=0")
            path.unlink()
            refused("changed=0 unavailable=1")
            path.write_bytes(data)
        for name in retired:
            path = root / name
            path.parent.mkdir()
            path.write_bytes(b"")
            refused("Retired saved Psi pipeline")
            path.unlink()
            path.parent.rmdir()
        alias = (root / retired[0]).parent
        alias.symlink_to(root / "absent")
        refused("Retired saved Psi pipeline")
        alias.unlink()
        check()
        print(f"Hosted CLI refused {2 * len(current)} edited or missing inputs, "
              f"{len(retired)} reintroduced files and one dangling link.")


if __name__ == "__main__":
    test_inputs(Path(sys.argv[1]).resolve(strict=True))
