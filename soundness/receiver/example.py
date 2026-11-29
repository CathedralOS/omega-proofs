"""Build a receiver example against the checkout used to generate its proof."""

import json
import re
import shutil

import verify


def run_example(compiler, out, name, *arguments):
    receiver = verify.ROOT / "receiver"
    manifest = (receiver / "Cargo.toml").read_text(encoding="utf-8")
    # Keep the receiver's locked dependencies when --compiler names a second
    # checkout. Cargo resolves path dependencies relative to the manifest.
    manifest = re.sub(
        r'path = "\.\./\.omega/([^"]+)"',
        lambda m: "path = " + json.dumps((compiler.resolve() / m[1]).as_posix()),
        manifest,
    )
    source = (receiver / "examples" / (name + ".rs")).as_posix()
    binary = name.replace("_", "-")
    manifest += f"\n[[bin]]\nname = {json.dumps(binary)}\npath = {json.dumps(source)}\n"
    directory = out.resolve() / "compiled" / name
    directory.mkdir(parents=True, exist_ok=True)
    project = directory / "Cargo.toml"
    project.write_text(manifest, encoding="utf-8")
    shutil.copyfile(receiver / "Cargo.lock", directory / "Cargo.lock")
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
