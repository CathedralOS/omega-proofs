"""Exercise the production receiver on two independently emitted proof modules."""

import json
import os
from pathlib import Path

import verify

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def native_probe(omega, compiler, out):
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    directory = out / "probe"
    directory.mkdir(exist_ok=True)
    packages = {
        "mathematical-kernel": "subsystems/compiler/psi/semantics/proofs/mathematical",
        "semantic-vocabulary": "subsystems/compiler/foundation/semantic-records",
        "terminal-codec": "subsystems/compiler/psi/artifact/codec",
        "terminal-wire": "subsystems/compiler/psi/artifact/wire",
        "terminal-psi": "subsystems/compiler/psi",
    }
    manifest = directory / "Cargo.toml"
    manifest.write_text(
        '[package]\nname="omega-module-roster-probe"\nversion="0.1.0"\nedition="2024"\n'
        '[[bin]]\nname="roster-probe"\npath='
        + json.dumps((HERE / "Probe.rs").as_posix())
        + "\n[dependencies]\n"
        + "\n".join(
            f"{name}={{path={json.dumps((compiler / 'source-rust' / rel).as_posix())}}}"
            for name, rel in packages.items()
        )
        + "\n",
        encoding="utf-8",
    )
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(compiler / "source/library"))
    laws = [
        (ROOT / "proofs" / port / "law.omg").read_text()
        for port in ["Eq.symm.Bool", "Bool.and_comm"]
    ]
    (directory / "law.omg").write_text("\n".join(laws), encoding="utf-8")
    (directory / "main.omg").write_text(
        (HERE / "example.omg").read_text(), encoding="utf-8"
    )
    inputs = [out / "received.psi", out / "requested.psi"]
    for path in inputs:
        verify.run(
            ["mbx", "exec", omega, "--emit-psi", path, "main.omg"],
            cwd=directory,
            env=env,
        )
    flags = [
        "--offline",
        "--manifest-path",
        manifest,
        "--target-dir",
        ROOT / "receiver/target",
    ]
    verify.run(["mbx", "clippy", *flags, "--all-targets", "--", "-D", "warnings"])
    result = verify.run(["mbx", "run", *flags, "--", *inputs])
    (out / "production.log").write_text(result, encoding="utf-8")
    return result
