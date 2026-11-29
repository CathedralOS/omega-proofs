"""Translate the family ends of build_recursor_type into ordered raw expression folds."""

import argparse
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from soundness.iota_formation.methods import arithmetic
from soundness.iota_formation.sites import builder
from soundness.iota_hypothesis.check import source_at


def once(text, marker):
    if text.count(marker) != 1:
        raise ValueError(f"Expected one {marker!r}")
    return text.split(marker)


def arith(text):
    # The statements below act on mathematical sizes within the machine ranges.
    return arithmetic(re.sub(r"\s+as\s+u32\b", "", text))


def expr(s):
    if m := re.fullmatch(
        r"arena\.insert\(Term::(Apply|Pi|Constant) \{ (\w+): ([^,]+), (\w+): ([^,]+), \}\)",
        s,
    ):
        a, b, op = {
            "Apply": ("function", "argument", "app"),
            "Pi": ("domain", "codomain", "pi"),
            "Constant": ("declaration", "levels", "const"),
        }[m[1]]
        if (a, b) != (m[2], m[4]):
            raise ValueError(s)
        return f"E.{op} ({expr(m[3])}) ({expr(m[5])})"
    if m := re.fullmatch(r"arena\.insert\(Term::Variable\(\s*(.+?)\s*,?\s*\)\)", s):
        return f"E.var ({arith(m[1])})"
    if m := re.fullmatch(r"shift\(arena, (\w+), ([^,]+), ([^,]+)\)", s):
        return f"E.shift ({arith(m[2])}) ({arith(m[3])}) {m[1]}"
    if m := re.fullmatch(
        r"arena\.insert\(Term::Sort\(Sort::Type\(Level::Parameter\((\w+)\)\)\)\)", s
    ):
        return f"E.sortParam {m[1]}"
    if s in ("id_levels.clone()", "id_levels"):
        return "id_levels"
    if s == "Vec::new()":
        return "[]"
    if s.endswith(".len()"):
        return s[:-6] + ".length"
    return arith(s)


def loop(s):
    if m := re.fullmatch(r"(\w+) in 0\.\.(\w+)", s):
        return m[1], f"List.range {m[2]}"
    if m := re.fullmatch(
        r"\((\w+), &(\w+)\) in (\w+)\.iter\(\)\.enumerate\(\)(\.rev\(\))?", s
    ):
        return f"({m[2]}, {m[1]})", m[3] + ".zipIdx" + (".reverse" if m[4] else "")
    if m := re.fullmatch(r"&(\w+) in (\w+)\.iter\(\)(\.rev\(\))?", s):
        return m[1], m[2] + (".reverse" if m[3] else "")
    raise ValueError(s)


def translate(code, final):
    # Every loop in these two sections mutates exactly one enclosing accumulator.
    def sequence():
        nonlocal code
        lines, written = [], set()
        while code and not code.startswith("}"):
            if code.startswith("for "):
                iterator, code = code[4:].split(" { ", 1)
                pat, values = loop(iterator)
                inner, acc = sequence()
                if not code.startswith("}") or len(acc) != 1:
                    raise ValueError(f"Invalid loop {iterator}: {acc}")
                code = code[1:].lstrip()
                (dest,) = acc
                rhs = f"({values}).foldl (fun {dest} {pat} => {'; '.join([*inner, dest])}) {dest}"
            else:
                stmt, code = code.split(";", 1)
                code = code.lstrip()
                match = re.fullmatch(r"(let (?:mut )?)?(\w+) = (.+)", stmt)
                if not match:
                    raise ValueError(stmt)
                dest, rhs = match[2], expr(match[3])
                if not match[1]:
                    written.add(dest)
            lines.append(f"let {dest} := {rhs}")
        return lines, written

    lines, _ = sequence()
    if code:
        raise ValueError(code)
    return "\n  ".join([*lines, final])


def project(src):
    ident = re.search(
        r"fn identity_levels\(arity: u32\) -> Vec<Level> \{\s*\(0\.\.(arity|0)\)\.map\(Level::Parameter\)\.collect\(\)\s*\}",
        src,
    )
    if not ident:
        raise ValueError("Review identity level enumeration")
    levels = "List.range " + ("level_arity" if ident[1] == "arity" else "0")
    code = " ".join(builder(src).split())
    _, body = once(code, ") -> TermHandle { ")
    header, body = once(body, "let mut motive_tys = Vec::with_capacity(nm); ")
    widths, sort = once(header, "let motive_sort = ")
    if widths != (
        "let nm = all_index_types.len(); let np = param_types.len(); let nc = ctors.len(); "
        "let id_levels = identity_levels(level_arity); "
    ):
        raise ValueError("Review block widths or identity levels")
    sort = expr(sort.strip().removesuffix(";"))
    prefix = "for (m, index_types_m) in all_index_types.iter().enumerate() { "
    if not body.startswith(prefix):
        raise ValueError("Review family enumeration")
    mot, body = once(body[len(prefix) :], "motive_tys.push(ty); } ")
    minor, tail = once(body, "minor_tys.push(minor); } ")
    if (
        not minor.startswith(
            "let mut minor_tys = Vec::with_capacity(nc); for (c, ctor) in ctors.iter().enumerate() { "
        )
        or minor.count("minor_tys") != 1
    ):
        raise ValueError("Review the minor telescope length or ordering")
    selected = "let target_index_types = &all_index_types[target_m]; "
    if not tail.startswith(selected):
        raise ValueError("Review target family selection")
    end = "result }"
    if not tail.endswith(end):
        raise ValueError("Review returned type")
    core, outer = once(tail[len(selected) : -len(end)], "for &minor_ty in ")
    outer = "for &minor_ty in " + outer
    motive = translate(mot, "ty")
    target = translate(core, "result")
    closing = translate(outer, "result")
    return f"""def builtMotive (base m level_arity np : Nat) (index_types_m : List E) : E :=
  let id_levels := {levels}
  let motive_sort := {sort}
  {motive}
def builtTail (base target_m level_arity np nm nc : Nat) (target_index_types : List E) : E :=
  let id_levels := {levels}
  {target}
def builtOuter (param_types motive_tys minor_tys : List E) (result : E) : E :=
  {closing}
"""


THEOREMS = (
    "motive_syntax",
    "result_syntax",
    "outer_syntax",
    "applied_family",
    "motive_formation",
    "target_formation",
    "whole_formation",
    "rows_formed",
    "generated_formation",
)
MUTANTS = (
    (
        "wrong_levels",
        "(0..arity).map(Level::Parameter)",
        "(0..0).map(Level::Parameter)",
        "motive_syntax",
    ),
    (
        "wrong_elimination_level",
        "Sort::Type(Level::Parameter(level_arity))",
        "Sort::Type(Level::Parameter(0))",
        "motive_syntax",
    ),
    (
        "wrong_motive_family",
        "let ind_const = arena.insert(Term::Constant {\n            declaration: base + m as u32,",
        "let ind_const = arena.insert(Term::Constant {\n            declaration: base,",
        "motive_syntax",
    ),
    (
        "wrong_tail_family",
        "declaration: base + target_m as u32,",
        "declaration: base,",
        "result_syntax",
    ),
    (
        "wrong_index_cut",
        "idx_ty, b as u32, m as u32",
        "idx_ty, 0, m as u32",
        "motive_syntax",
    ),
    (
        "swapped_major_application",
        "function: result,\n        argument: major_var,",
        "function: major_var,\n        argument: result,",
        "result_syntax",
    ),
    (
        "wrong_target_motive",
        "1 + ni + nc + (nm - 1 - target_m)",
        "1 + ni + nc + target_m",
        "result_syntax",
    ),
    ("wrong_result_spine", "1 + (ni - 1 - b)", "1 + b", "result_syntax"),
    (
        "wrong_major",
        "let major_var = arena.insert(Term::Variable(0));",
        "let major_var = arena.insert(Term::Variable(1));",
        "result_syntax",
    ),
    (
        "wrong_index_order",
        "target_index_types.iter().enumerate().rev()",
        "target_index_types.iter().enumerate()",
        "result_syntax",
    ),
    (
        "wrong_minor_order",
        "for &minor_ty in minor_tys.iter().rev()",
        "for &minor_ty in minor_tys.iter()",
        "outer_syntax",
    ),
)


def check(lean, compiler, out):
    out.mkdir(parents=True, exist_ok=True)
    src = source_at(compiler)
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {version}," not in subprocess.check_output(
        [lean, "--version"], text=True
    ):
        raise ValueError("Unexpected Lean version")
    template = (HERE / "Family.lean.in").read_text(encoding="utf8")

    def run(name, origin, failed=None):
        body = template.replace("@@SOURCE@@", project(origin))
        names = THEOREMS
        if failed:
            body = body.split("universe u")[0] + "end Omega.FamilyType\n"
            names = THEOREMS[:3]
        file = out / (name + ".lean")
        file.write_text(
            body
            + "".join(f"\n#print axioms Omega.FamilyType.{n}" for n in names)
            + "\n",
            encoding="utf8",
        )
        flags = [] if failed else ["-o", "Family.olean"]
        p = subprocess.run(
            [lean, "-DwarningAsError=true", *flags, file.name],
            cwd=out,
            check=False,
            capture_output=True,
            encoding="utf8",
        )
        log = p.stdout + p.stderr
        (out / (name + ".log")).write_text(log, encoding="utf8")
        if failed:
            if p.returncode == 0 or not re.search(
                rf"'{re.escape('Omega.FamilyType.' + failed)}' depends on axioms: \[[^\]]*sorryAx",
                log,
            ):
                raise ValueError(f"{name} failed to discriminate {failed}\n{log}")
        elif p.returncode or any(
            f"'Omega.FamilyType.{n}' depends on axioms: [propext, Quot.sound]"
            not in log
            for n in names
        ):
            raise ValueError(log)

    from soundness.iota_family_type import grants

    run("Family", src)
    grants.check(lean, compiler, out, src)
    for name, left, right, failed in MUTANTS:
        start, end = once(src, left)
        run(name, start + right + end, failed)
    print(
        f"Recursor family motives, target and telescope formation verified; {len(MUTANTS)} controls rejected."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=ROOT / ".out/iota-family-type")
    args = parser.parse_args()
    check(args.lean, ROOT / ".omega", args.out)
