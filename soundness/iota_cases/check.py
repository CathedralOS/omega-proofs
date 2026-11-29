"""Run native mutual and function-recursion equations through the public receiver."""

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
        raise ValueError("native iota cases require the clean pinned compiler")
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    deps = {
        "mathematical-kernel": "psi/semantics/proofs/mathematical",
        "semantic-vocabulary": "foundation/semantic-records",
        "terminal-wire": "psi/artifact/wire",
    }
    manifest = out / "Cargo.toml"
    manifest.write_text(
        '[package]\nname="omega-iota-cases"\nversion="0.1.0"\nedition="2024"\n'
        '[[bin]]\nname="iota-cases"\npath='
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
    lines = report.splitlines()
    mutual = "; opposite equation Kernel(TypeMismatch); changed request KernelCarrierMismatch"
    if len({s for s in lines if s.endswith(mutual)}) != 9:
        raise ValueError(f"Incomplete mutual recursor receiver results in {out}")
    expected = {
        "WrongTargetA: Kernel(ArgumentTypeMismatch), expected mutual member 0, actual 1",
        "WrongTargetB: Kernel(ArgumentTypeMismatch), expected mutual member 1, actual 0",
        "Indexed Major: Ok(())",
        "Indexed ChildBit(false): Ok(())",
        "Indexed Major with other major's request: KernelCarrierMismatch",
    }
    if not expected.issubset(lines) or not all(
        any(line.startswith(f"Indexed {name}: Err(Kernel({kind} ") for line in lines)
        for name, kind in (
            ("OtherMajor", "TypeMismatch"),
            ("ChildBit(true)", "TypeMismatch"),
            ("WrongChildIndex", "ArgumentTypeMismatch"),
            ("WrongMajorIndex", "ArgumentTypeMismatch"),
        )
    ):
        raise ValueError(f"Missing receiver decision or wrong diagnostic in {out}")
    print(
        "Compiled recursors passed nine value checks and 36 public receiver decisions.",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/iota-cases")
    args = parser.parse_args()
    check(args.compiler, args.out)
