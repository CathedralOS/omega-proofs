"""Check which opaque declarations a generated sibling recursor can introduce."""

import os
import re
import subprocess
from pathlib import Path

from soundness.iota_formation.sites import builder
from soundness.key_framing.source import contains
from soundness.levels.check_rust import replace_once
from soundness.receiver.example import run_example

HERE = Path(__file__).resolve().parent

GUARDS = (
    (
        "canonical recursor type",
        "if !arena.structurally_equal(rec_decl.ty, expected_rec_ty)",
    ),
    (
        "bodyless recursor",
        "|| rec_decl.body.is_some() || rec_decl.level_arity != level_arity + 1",
    ),
    (
        "select supplied declaration",
        "let rec_pos = position + nm + nc + m; let rec_decl = &declarations[rec_pos];",
    ),
    (
        "recursor tag",
        "rec_decl.kind != (DeclarationKind::Recursor { inductive: base + m as u32, })",
    ),
    (
        "select generated declaration",
        "let expected_rec_ty = build_recursor_type(arena, base, m, level_arity, &param_types, &all_index_types, &parsed_ctors,);",
    ),
    ("select sibling", "let target_m = rec_field.target_inductive;"),
    (
        "sibling ordinal",
        "let target_rec_decl = recursor.block_base + (nm + nc + target_m) as u32;",
    ),
    (
        "generated reference",
        "let mut prefix = arena.insert(Term::Constant { declaration: target_rec_decl, levels: rec_levels.to_vec(), });",
    ),
)


def source_guards(source):
    for label, fragment in GUARDS:
        contains(label, source, fragment)
    # The entire minor list occurs in the shared telescope. Abstracting its
    # elements is valid because construction does not read the selected target.
    start = "let mut minor_tys = Vec::with_capacity(nc);"
    stop = "minor_tys.push(minor);"
    text = builder(source)
    if text.count(start) != 1 or text.count(stop) != 1:
        raise ValueError("Review the constructor minor loop")
    minor = text.split(start)[1].split(stop)[0]
    if re.search(r"\btarget_m\b", minor):
        raise ValueError("Constructor minors depend on the selected recursor")


def check(lean, compiler, out, source):
    source_guards(source)
    signature = (
        compiler
        / "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/signature.rs"
    ).read_text(encoding="utf8")
    contains(
        "ordinary opaque declaration",
        signature,
        "pub fn is_assumption(&self) -> bool { self.body.is_none() && matches!(self.kind, DeclarationKind::Ordinary) }",
    )
    for before, after in (
        ("!arena.structurally_equal(rec_decl.ty, expected_rec_ty)", "false"),
        ("rec_decl.body.is_some()", "false"),
        (
            "recursor.block_base + (nm + nc + target_m) as u32",
            "recursor.block_base + (nm + target_m) as u32",
        ),
        ("let extra = (nm + c) as u32;", "let extra = (nm + target_m) as u32;"),
    ):
        changed = replace_once(source, before, after)
        try:
            source_guards(changed)
        except ValueError:
            continue
        raise ValueError(f"The grant audit missed the change to {before}")

    env = dict(
        os.environ,
        LEAN_PATH=str(out.resolve()) + os.pathsep + os.environ.get("LEAN_PATH", ""),
    )
    template = (HERE / "Grants.lean").read_text(encoding="utf8")

    def run(name, code, failure=None):
        path = out / (name + ".lean")
        path.write_text(code, encoding="utf8")
        result = subprocess.run(
            [lean, "-DwarningAsError=true", "-o", name + ".olean", path.name],
            cwd=out,
            env=env,
            check=False,
            capture_output=True,
            encoding="utf8",
        )
        log = result.stdout + result.stderr
        (out / (name + ".log")).write_text(log, encoding="utf8")
        if failure:
            expected = rf"'Omega\.FamilyType\.Grants\.{failure}' depends on axioms: \[[^\]]*sorryAx"
            if not result.returncode or not re.search(expected, log):
                raise RuntimeError(f"{name} did not fail the intended theorem\n{log}")
        elif result.returncode:
            raise RuntimeError(log)
        return log

    run("Closure", (HERE.parent / "closure/Closure.lean").read_text(encoding="utf8"))
    log = run("Grants", template)
    for name, axioms in (
        ("tail_mentions", "propext, Quot.sound"),
        ("shared_mentions", "propext, Quot.sound"),
        ("sibling_authorization", "propext, Classical.choice, Quot.sound"),
    ):
        if f"'Omega.FamilyType.Grants.{name}' depends on axioms: [{axioms}]" not in log:
            raise RuntimeError(log)

    for name, old, new, failed in (
        (
            "skip_first_motive",
            "builtOuter params (rows base lvl params.length 0 indices) minors",
            "builtOuter params ((rows base lvl params.length 0 indices).drop 1) minors",
            "shared_mentions",
        ),
        (
            "treat_recursor_as_opaque",
            "(sig i).ordinary && (sig i).body.isNone",
            "(sig i).body.isNone",
            "sibling_authorization",
        ),
    ):
        run(name, replace_once(template, old, new), failed)

    observed = run_example(compiler, out, "mutual_recursor_grants")
    (out / "grants_compiled.log").write_text(observed, encoding="utf8")
    if (
        "Both recursors require only grant 0; B reduces through its A sibling to One."
        not in observed.splitlines()
    ):
        raise RuntimeError(observed)
