"""Run dependent recursor formation cases through the public receiver."""

import argparse
import json
from pathlib import Path

import verify

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def check(compiler, out):
    compiler = compiler.resolve()
    if (
        verify.run(["git", "-C", compiler, "rev-parse", "HEAD"]).strip()
        != (ROOT / "omega-revision").read_text().strip()
        or verify.run(["git", "-C", compiler, "status", "--porcelain"]).strip()
    ):
        raise ValueError("formation cases require the clean pinned compiler")
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    deps = {
        "mathematical-kernel": "psi/semantics/proofs/mathematical",
        "semantic-vocabulary": "foundation/semantic-records",
        "terminal-wire": "psi/artifact/wire",
    }
    manifest = out / "Cargo.toml"
    manifest.write_text(
        '[package]\nname="omega-iota-formation-cases"\nversion="0.1.0"\nedition="2024"\n'
        '[[bin]]\nname="iota-formation-cases"\npath='
        + json.dumps((HERE / "Probe.rs").as_posix())
        + "\n[dependencies]\n"
        + "\n".join(
            f"{name}={{path={json.dumps((compiler / 'source-rust/subsystems/compiler' / rel).as_posix())}}}"
            for name, rel in deps.items()
        )
        + "\n",
        encoding="utf-8",
    )
    flags = [
        "--offline",
        "--manifest-path",
        manifest,
        "--target-dir",
        ROOT / "receiver/target",
    ]
    verify.run(["mbx", "clippy", *flags, "--all-targets", "--", "-D", "warnings"])
    report = verify.run(["mbx", "run", *flags])
    (out / "receiver.log").write_text(report, encoding="utf-8")

    expected = [
        *(f"recursive field {b} accepted; opposite child result TypeMismatch" for b in ("false", "true")),
        "recursor type None accepted",
        *(
            f"recursor type {site} ArgumentTypeMismatch"
            for site in (
                "FieldEvidence",
                "RecursiveDomain",
                "HypothesisIndex",
                "OutputIndex",
            )
        ),
        "different recursive child TypeMismatch",
        "well-formed forged declaration InvalidRecursorType",
        *(
            f"fold {b} accepted; opposite value TypeMismatch; changed demand KernelCarrierMismatch"
            for b in ("false", "true")
        ),
    ]
    decisions = [
        line
        for line in report.splitlines()
        if line.startswith(
            (
                "recursor type ",
                "recursive field ",
                "different recursive child ",
                "well-formed forged declaration ",
                "fold ",
            )
        )
    ]
    if decisions != expected:
        raise ValueError(
            f"Unexpected public receiver decisions in {out / 'receiver.log'}"
        )
    print(
        "The receiver accepted the named dependent recursor type, both closed bit equations and both recursive field selections, and refused all twelve negative controls.",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/iota-formation-cases")
    args = parser.parse_args()
    check(args.compiler, args.out)
