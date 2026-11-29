"""Check all de Bruijn variable positions in the generated native recursor type."""

import ast
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
SITES = (
    ("motive_param", "p_var"),
    ("motive_index", "i_var"),
    ("minor_motive", "motive_var"),
    ("minor_param", "p_var"),
    ("minor_field", "f_var"),
    ("ih_motive", "ih"),
    ("ih_field", "f_app"),
    ("ih_local", "x_var"),
    ("tail_motive", "result"),
    ("tail_index", "i_var"),
    ("tail_major", "major_var"),
    ("domain_param", "p_var"),
    ("domain_index", "i_var"),
)
# A change to binder introduction can change the meaning of every ordinal even with unchanged arithmetic.
BINDERS = (
    "for (m, index_types_m) in all_index_types.iter().enumerate()",
    "let ni_m = index_types_m.len();",
    "for a in 0..np",
    "for b in 0..ni_m",
    "let mut ty = arena.insert(Term::Pi { domain: major_ty, codomain: motive_sort, });",
    "for (b, &idx_ty) in index_types_m.iter().enumerate().rev()",
    "ty = arena.insert(Term::Pi { domain: shifted_idx, codomain: ty, });",
    "motive_tys.push(ty);",
    "for (c, ctor) in ctors.iter().enumerate()",
    "let nf = ctor.field_types.len();",
    "let nr = ctor.recursive_fields.len();",
    "for a in 0..np",
    "for j in 0..nf",
    "let mut minor = codomain;",
    "for (q, rec) in ctor.recursive_fields.iter().enumerate().rev()",
    "let j = rec.field_index;",
    "let r = rec.arg_binders.len();",
    "for m in 0..r",
    "for (m, &arg_dom) in rec.arg_binders.iter().enumerate().rev()",
    "ih = arena.insert(Term::Pi { domain: s2, codomain: ih, });",
    "minor = arena.insert(Term::Pi { domain: ih, codomain: minor, });",
    "for (j, &field_ty) in ctor.field_types.iter().enumerate().rev()",
    "minor = arena.insert(Term::Pi { domain: shifted_field, codomain: minor, });",
    "minor_tys.push(minor);",
    "let target_index_types = &all_index_types[target_m];",
    "let ni = target_index_types.len();",
    "for b in 0..ni",
    "for a in 0..np",
    "for b in 0..ni",
    "result = arena.insert(Term::Pi { domain: major_domain, codomain: result, });",
    "for (b, &idx_ty) in target_index_types.iter().enumerate().rev()",
    "result = arena.insert(Term::Pi { domain: shifted_idx, codomain: result, });",
    "for &minor_ty in minor_tys.iter().rev()",
    "result = arena.insert(Term::Pi { domain: minor_ty, codomain: result, });",
    "for &motive_ty in motive_tys.iter().rev()",
    "result = arena.insert(Term::Pi { domain: motive_ty, codomain: result, });",
    "for &param_ty in param_types.iter().rev()",
    "result = arena.insert(Term::Pi { domain: param_ty, codomain: result, });",
)


def expression(raw, env):
    """Return natural denotation and conditions for non-wrapping Rust intermediate operations."""
    raw = " ".join(raw.strip().removesuffix(",").split())
    if raw.endswith(" as u32"):
        value, safe = expression(raw.removesuffix(" as u32"), env)
        return "(wire " + value + ")", [*safe, value + " < 4294967296"]
    raw = re.sub(r"\b(extra|m_and_minors) as usize\b", r"\1", raw)

    def translate(node):
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub)):
            a, left = translate(node.left)
            b, right = translate(node.right)
            add = isinstance(node.op, ast.Add)
            value = f"({a} {'+' if add else '-'} {b})"
            obligation = value + " < 4294967296" if add else f"{b} ≤ {a}"
            return value, left + right + [obligation]
        if (
            isinstance(node, ast.Constant)
            and type(node.value) is int
            and node.value >= 0
        ):
            return str(node.value), []
        if isinstance(node, (ast.Name, ast.Attribute)) and ast.unparse(node) in env:
            return env[ast.unparse(node)]
        raise ValueError(f"Unsupported binder expression {raw}")

    return translate(ast.parse(raw, mode="eval").body)


LOOPS = {
    "M": "for (m, index_types_m) in all_index_types.iter().enumerate()",
    "C": "for (c, ctor) in ctors.iter().enumerate()",
    "Q": "for (q, rec) in ctor.recursive_fields.iter().enumerate().rev()",
    "P": "for a in 0..np",
    "MI": "for b in 0..ni_m",
    "F": "for j in 0..nf",
    "L": "for m in 0..r",
    "I": "for b in 0..ni",
}
SITE_LOOPS = [
    "M P",
    "M MI",
    "C",
    "C P",
    "C F",
    "C Q",
    "C Q",
    "C Q L",
    "",
    "I",
    "",
    "P",
    "I",
]


def scopes(body):
    spans = []
    for m in re.finditer(r"\bfor\s+[^{};]+\{", body):
        intro = " ".join(m[0][:-1].split())
        name = next((k for k, v in LOOPS.items() if v == intro), intro)
        depth = 1
        for i in range(m.end(), len(body)):
            depth += (body[i] == "{") - (body[i] == "}")
            if depth == 0:
                spans.append((m.end(), i, name))
                break
        else:
            raise ValueError("Unclosed binder loop")
    return spans


def project(src):
    match = re.search(
        r"\nfn build_recursor_type\(.*?^\}", src, re.MULTILINE | re.DOTALL
    )
    if not match:
        raise ValueError("Missing native recursor builder")
    body = re.sub(r"//[^\n]*", "", match.group())
    packed = " ".join(body.split())
    tail = packed
    for item in BINDERS:
        if item not in tail:
            raise ValueError(f"Review binder group construction at {item}")
        tail = tail.split(item, 1)[1]
    for name, rhs in (
        ("nm", "all_index_types.len()"),
        ("np", "param_types.len()"),
        ("nc", "ctors.len()"),
    ):
        if f"let {name} = {rhs};" not in packed:
            raise ValueError(f"Review {name} telescope source")
    variables = list(
        re.finditer(
            r"let (?:mut )?(\w+) = arena\.insert\(Term::Variable\((.*?)\)\);",
            body,
            re.DOTALL,
        )
    )
    if [m[1] for m in variables] != [v for _, v in SITES] or body.count(
        "Term::Variable("
    ) != len(SITES):
        raise ValueError("Review source order and scope of every recursor variable")
    env = {
        n: (n, [])
        for n in ["nm", "np", "nc", "ni", "a", "b", "c", "nf", "nr", "j", "r", "m", "q"]
    }
    env.update(ni_m=("ni", []), target_m=("target", []))
    for alias in ("extra", "m_and_minors"):
        rhs = re.findall(rf"let {alias} = ([^;]+);", body)
        if len(rhs) != 1:
            raise ValueError(f"Review {alias}")
        env[alias] = expression(rhs[0], env)
    code = (HERE / "Binders.lean.in").read_text(encoding="utf-8")
    spans = scopes(body)
    for (site, _), occurrence, loops in zip(SITES, variables, SITE_LOOPS, strict=True):
        active = [
            name for start, end, name in spans if start <= occurrence.start() < end
        ]
        if active != loops.split():
            raise ValueError(f"{site} occurs under {active}, expected {loops}")
        raw = occurrence[2]
        scope = env.copy()
        if site == "minor_motive":
            scope["ctor.target_inductive"] = ("target", [])
        if site == "ih_motive":
            scope["rec.target_inductive"] = ("target", [])
        tag = "@@" + site.upper() + "@@"
        if code.count(tag) != 1:
            raise ValueError(f"Expected {tag}")
        value, safe = expression(raw, scope)
        code = code.replace(tag, value)
        safety = "@@SAFE_" + site.upper() + "@@"
        if code.count(safety) != 1:
            raise ValueError(f"Expected {safety}")
        code = code.replace(safety, " ∧ ".join(dict.fromkeys(safe)) or "True")
    return code


def run(lean, out, name, text):
    out.mkdir(parents=True, exist_ok=True)
    src = out / (name + ".lean")
    src.write_text(text, encoding="utf-8")
    result = subprocess.run(
        [lean, src.resolve()],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    output = result.stdout + result.stderr
    (out / (name + ".log")).write_text(output, encoding="utf-8")
    return result.returncode, output


# Each negative uses valid Rust arithmetic and changes one source occurrence.
MUTATIONS = {
    "motive_param": ("ni_m + m +", "ni_m +"),
    "motive_index": ("ni_m - 1 - b", "b"),
    "minor_motive": ("nr + nf + c +", "nr + nf +"),
    "minor_param": ("nr + nf +", "nf +"),
    "minor_field": ("nr +", "0 +"),
    "ih_motive": ("r + q + nf +", "r + nf +"),
    "ih_field": ("r + q +", "q +"),
    "ih_local": ("r - 1 - m", "m"),
    "tail_motive": ("1 + ni + nc +", "ni + nc +"),
    "tail_index": ("1 +", "0 +"),
    "tail_major": ("0", "1"),
    "domain_param": ("ni + m_and_minors as usize +", "ni +"),
    "domain_index": ("ni - 1 - b", "b"),
}


def axiom_line(site):
    base = f"'Omega.Iota.Binders.{site}'"
    return base + (
        " does not depend on any axioms"
        if site == "tail_major"
        else " depends on axioms: [propext, Quot.sound]"
    )


def check(lean, src, out):
    code = project(src)
    status, report = run(lean, out, "Binders", code)
    expected = [axiom_line(name) for name, _ in SITES]
    if status or report.splitlines() != expected:
        raise RuntimeError(
            f"Unexpected recursor variable proof or axiom declarations:\n{report}"
        )
    prefix, separator, body = src.partition("\nfn build_recursor_type(")
    function, suffix = body.split("\n}", 1)
    occurrences = list(
        re.finditer(
            r"let (?:mut )?(\w+) = arena\.insert\(Term::Variable\((.*?)\)\);",
            function,
            re.DOTALL,
        )
    )
    for (site, _), occurrence in zip(SITES, occurrences, strict=True):
        old, new = MUTATIONS[site]
        expression = occurrence[2]
        if expression.count(old) != 1:
            raise ValueError(f"Review {site} mutation")
        changed = (
            function[: occurrence.start(2)]
            + expression.replace(old, new)
            + function[occurrence.end(2) :]
        )
        mutant = project(prefix + separator + changed + "\n}" + suffix)
        status, log = run(lean, out, "reject_" + site, mutant)
        # Lean reports recovered failed theorems with sorryAx, identifying exactly the failed statement.
        reported = [
            line for line in log.splitlines() if line.startswith("'Omega.Iota.Binders.")
        ]
        failed = [line for line in reported if "sorryAx" in line]
        others = [line for line in reported if line not in failed]
        if (
            status == 0
            or "error:" not in log
            or len(failed) != 1
            or not failed[0].startswith(f"'Omega.Iota.Binders.{site}' ")
            or others != [line for line in expected if line != axiom_line(site)]
        ):
            raise RuntimeError(
                f"{site} mutation failed outside the intended theorem:\n{log}"
            )
    # The arithmetic can stay identical while a reversed Pi wrapper changes the context.
    bad = "for (q, rec) in ctor.recursive_fields.iter().enumerate().rev()"
    try:
        project(
            prefix
            + separator
            + function.replace(bad, bad.removesuffix(".rev()"))
            + "\n}"
            + suffix
        )
    except ValueError as exc:
        if "binder group construction" not in str(exc):
            raise
    else:
        raise RuntimeError(
            "Reordering induction hypotheses must invalidate the source projection"
        )
    print(
        "Lean resolved all 13 recursor variables and their intermediate arithmetic. It rejected 13 source mutations; the projection also refused reversed hypothesis scope.",
        flush=True,
    )


if __name__ == "__main__":
    import argparse

    from soundness.iota.check import source

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument(
        "--out", type=Path, default=HERE.parents[1] / ".out/iota-binders"
    )
    args = parser.parse_args()
    check(args.lean, source(HERE.parents[1] / ".omega"), args.out)
