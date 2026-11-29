"""Compile and run the dependent binder comparisons through the public pinned Rust kernel."""

import argparse
import json
from pathlib import Path

import verify

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def check(compiler, out):
    revision = (ROOT / "omega-revision").read_text().strip()
    if verify.run(["git", "-C", compiler, "rev-parse", "HEAD"]).strip() != revision:
        raise ValueError("binder cases need the project's pinned Omega checkout")
    if verify.run(["git", "-C", compiler, "status", "--porcelain"]).strip():
        raise ValueError("binder cases need a clean compiler checkout")
    project = out.resolve() / "probe"
    project.mkdir(parents=True, exist_ok=True)
    kernel = (
        compiler.resolve()
        / "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical"
    )
    manifest = project / "Cargo.toml"
    manifest.write_text(
        '[package]\nname="omega-binder-cases"\nversion="0.1.0"\nedition="2024"\n'
        '[[bin]]\nname="binder-cases"\npath='
        + json.dumps((HERE / "Probe.rs").as_posix())
        + "\n[dependencies]\nmathematical-kernel={path="
        + json.dumps(kernel.as_posix())
        + "}\n",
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
    (out / "kernel.log").write_text(report, encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/binder-cases")
    args = parser.parse_args()
    check(args.compiler, args.out)
