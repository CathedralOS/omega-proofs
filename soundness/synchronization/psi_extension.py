"""Build one extension in a fresh environment without changing the v1 host."""
from contextlib import contextmanager
import os
from pathlib import Path
import tempfile

import verify

SOURCE = Path(__file__).resolve().parent


@contextmanager
def checked_host(lean, check_theorems, modules, main, *, build=False):
    with tempfile.TemporaryDirectory(prefix="omega-psi-extension-") as tmp:
        out = Path(tmp)
        env = {**os.environ, "LEAN_PATH": tmp}
        for module, theorems in modules.items():
            emit = ["-c", out / f"{module}.c"] if build else []
            report = verify.run(
                [lean, "-DwarningAsError=true", *emit, "-o", out / f"{module}.olean", f"{module}.lean"],
                cwd=SOURCE, env=env,
            )
            check_theorems(report, {f"Omega.Synchronization.{k}": v for k, v in theorems.items()})
        if build:
            prefix = Path(verify.run([lean, "--print-prefix"], env=env).strip())
            host = out / main
            verify.run([lean, "-DwarningAsError=true", "-c", out / f"{main}.c", f"{main}.lean"],
                       cwd=SOURCE, env=env)
            verify.run([prefix / "bin" / "leanc", "-O2", "-o", host, *sorted(out.glob("*.c"))],
                       cwd=SOURCE, env=env)
            yield out, env, [host]
        else:
            yield out, env, [lean, "-DwarningAsError=true", "--run", f"{main}.lean"]


def publish(host, target):
    with target.open("xb") as output:
        output.write(host.read_bytes())
    target.chmod(0o755)
    print(f"Built {target}", flush=True)
