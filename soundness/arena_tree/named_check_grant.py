"""Replay the named Check's certificate with an independently constructed caller request."""

from pathlib import Path
import re

import verify
from soundness.arena_tree import cache_journal
from soundness.arena_tree.scope_observer import SOURCE, COMPANIONS, replace_once

HERE = Path(__file__).resolve().parent
MARK = "named grant "


def run(compiler, out, baseline):
    probe = out / "named-grant"
    probe.mkdir(parents=True, exist_ok=True)
    base = compiler.resolve() / "source-rust/subsystems/compiler"
    manifest = (out / "public/Cargo.toml").read_text(encoding="utf8")
    manifest = replace_once(manifest, "[dependencies]", '[dependencies]\n'
        f'terminal-wire={{path="{(base / "psi/artifact/wire").as_posix()}"}}\n'
        f'semantic-vocabulary={{path="{(base / "foundation/semantic-records").as_posix()}"}}')
    (probe / "Cargo.toml").write_text(manifest, encoding="utf8")
    for name in (SOURCE, *COMPANIONS):
        source = (HERE / name).read_text(encoding="utf8")
        if name == SOURCE:
            check = """mathematical_kernel::check_type(&mut arena, &context, named, ty, &mut Budget::default())
        .unwrap();"""
            source = replace_once(source, check, check + "\n    " + (HERE / "named_check_grant.rs.in").read_text(encoding="utf8"))
        (probe / name).write_text(source, encoding="utf8")
    output = verify.run(["mbx", "run", "--offline", "--quiet", "--manifest-path", probe.resolve() / "Cargo.toml",
                         "--target-dir", HERE.parents[1] / "receiver/target", "--example", "trees"], cwd=compiler)
    (probe / "result.log").write_text(output, encoding="utf8")
    return render(output, baseline)


def render(output, baseline):
    def clean(text):
        return [line for line in text.splitlines() if not line.startswith((MARK,"mbx["))]
    if clean(output) != clean(baseline):
        raise ValueError("Grant calls changed the named public fixture")
    line, = (line for line in output.splitlines() if line.startswith(MARK))
    m = re.fullmatch(r"named grant (\d+) (\d+) (\d+) (\d+) accept 0 used (0) missing (0)", line)
    if m is None:
        raise ValueError(f"Unexpected Rust grant policy result: {line}")
    w, e = [(int(m[i]),int(m[i+1])) for i in (1,3)]
    roots, rows = cache_journal.fixture_rows(baseline.splitlines(), "leafcache")
    universe, alias = roots[0],roots[4]
    if rows.get(w) != ("lam",(alias,alias)) or rows.get(e) != ("pi",(alias,universe)):
        raise ValueError("The policy result names different physical roots")
    text = (HERE / "NamedCheckGrant.lean.in").read_text(encoding="utf8")
    return (text.replace("@@WITNESS@@", cache_journal.lean_key(w)).replace("@@REQUEST@@", cache_journal.lean_key(e))
            .replace("@@USED@@", m[5]).replace("@@MISSING@@", m[6]))
