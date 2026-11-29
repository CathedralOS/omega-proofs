import os
import re
from pathlib import Path

import verify

HERE = Path(__file__).resolve().parent


def check(lean, compiler, out, table_dir):
    from .source import check_source

    check_source(compiler)
    out.mkdir(parents=True, exist_ok=True)
    if not (table_dir / "Table.olean").is_file():
        raise ValueError("Compile the term table proof before checking the envelope")
    env = dict(os.environ, LEAN_PATH=str(table_dir.resolve()))
    src = HERE / "Framing.lean"
    report = verify.run([lean, "-DwarningAsError=true", src], env=env)
    (out / "framing.log").write_text(report, encoding="utf-8")
    for name in ("envelope_decodes", "statement_unique", "write_statement"):
        if (
            f"'Omega.KeyFraming.{name}' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]"
        ) not in report.splitlines():
            raise ValueError(report)

    variants = [
        (
            "swap_kind_indices",
            "word.put m (word.put i (word.put p",
            "word.put i (word.put m (word.put p",
            "ok := by intro k",
        ),
        (
            "lose_definition_body",
            "some v => 1 :: a.put v bs",
            "some _ => 0 :: bs",
            "ok := by intro v",
        ),
        ("discard_high_byte", "(n.val / 16777216).toUInt8", "(0 : UInt8)", "omega}"),
        (
            "swap_certificate_counts",
            "word.put arity (word.put count",
            "word.put count (word.put arity",
            "exact ⟨a,hs,by simp",
        ),
    ]
    text = src.read_text(encoding="utf-8")
    for name, old, new, owner in variants:
        if text.count(old) != 1 or text.count(owner) != 1:
            raise ValueError(f"Review framing control {name}")
        changed = out / (name + ".lean")
        changed.write_text(text.replace(old, new), encoding="utf-8")
        fail = verify.run(
            [lean, "-DwarningAsError=true", changed], env=env, expected=(1,)
        )
        (out / (name + ".log")).write_text(fail, encoding="utf-8")
        line = text[: text.index(owner)].count("\n") + 1
        if not re.search(rf":{line}:\d+: error:", fail):
            raise ValueError(f"{name} failed outside its proof: {fail}")
