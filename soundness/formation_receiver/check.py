"""Check compiled dependent formation and application through the public receiver."""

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
        '[package]\nname="omega-formation-receiver"\nversion="0.1.0"\nedition="2024"\n'
        '[[bin]]\nname="formation-receiver"\npath='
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
    markers = {
        "receiver totals: 19 accepted, 90 refused",
        "sort table: 8 symbolic shapes, 16 ground instances, changed requests rejected",
        "symbolic declaration controls: missing operands and wrong relevance rejected",
        "dependent scope: both binders checked and malformed scopes rejected",
        "dependent application: exact substituted argument, closed equality accepted, three changes rejected",
    }
    if not markers.issubset(report.splitlines()):
        raise ValueError(f"Incomplete formation receiver decisions in {out}")
    print(
        "Compiled Pi/Sigma formation and dependent application passed all 109 receiver decisions.",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/formation-receiver")
    args = parser.parse_args()
    check(args.compiler, args.out)
