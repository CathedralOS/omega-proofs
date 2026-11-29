"""Check beta-exposed constructors and two dependent indices at the public receiver."""

import argparse
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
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
        raise ValueError("dependent index cases require the clean pinned compiler")
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    deps = {
        "mathematical-kernel": "psi/semantics/proofs/mathematical",
        "semantic-vocabulary": "foundation/semantic-records",
        "terminal-wire": "psi/artifact/wire",
    }
    manifest = out / "Cargo.toml"
    manifest.write_text(
        '[package]\nname="omega-index-receiver"\nversion="0.1.0"\nedition="2024"\n'
        '[[bin]]\nname="index-receiver"\npath='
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
    expected = {
        f"branch={branch} index={bit}: computed {branch}, accepted; false equation TypeMismatch; changed request KernelCarrierMismatch"
        for branch in ("false", "true")
        for bit in ("false", "true")
    }
    expected.update(
        f"{place}: ArgumentTypeMismatch, both dependent types confirmed"
        for place in ("constructor witness", "recursor index", "major family")
    )
    expected.add(
        "constructor declaration 2: ArgumentTypeMismatch, expected Id Two b b, received Id Two zero zero"
    )
    if not expected.issubset(report.splitlines()):
        raise ValueError(f"Incomplete dependent index receiver checks at {out}")
    print("Dependent index receiver: all checks passed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/index-receiver")
    args = parser.parse_args()
    check(args.compiler, args.out)
