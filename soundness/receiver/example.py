"""Build a receiver example against the checkout used to generate its proof."""

import json
import re
import shutil

import verify


def run_example(compiler, out, name, *arguments):
    receiver = verify.ROOT / "receiver"
    return run_locked_binary(
        compiler,
        out,
        receiver,
        receiver / "examples" / (name + ".rs"),
        name,
        *arguments,
    )


def run_locked_binary(compiler, out, crate, source, name, *arguments):
    manifest = (crate / "Cargo.toml").read_text(encoding="utf-8")
    # Keep the receiver's locked dependencies when --compiler names a second
    # checkout. Cargo resolves path dependencies relative to the manifest.
    manifest, replaced = re.subn(
        r'path = "(?:\.\./)+\.omega/([^"]+)"',
        lambda m: "path = " + json.dumps((compiler.resolve() / m[1]).as_posix()),
        manifest,
    )
    if replaced == 0 or re.search(r'path\s*=\s*"\.\.', manifest):
        raise ValueError(f"Review compiler dependencies in {crate / 'Cargo.toml'}")
    binary = name.replace("_", "-")
    manifest += f"\n[[bin]]\nname = {json.dumps(binary)}\npath = {json.dumps(source.resolve().as_posix())}\n"
    directory = out.resolve() / "compiled" / name
    directory.mkdir(parents=True, exist_ok=True)
    project = directory / "Cargo.toml"
    project.write_text(manifest, encoding="utf-8")
    shutil.copyfile(crate / "Cargo.lock", directory / "Cargo.lock")
    return verify.run(
        [
            "mbx",
            "run",
            "--quiet",
            "--locked",
            "--manifest-path",
            project,
            "--bin",
            binary,
            "--",
            *arguments,
        ],
        cwd=compiler,
    )
