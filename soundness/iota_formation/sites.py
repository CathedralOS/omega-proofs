"""Verify the nine context shifts in the pinned recursor type builder."""

import re
from pathlib import Path

from soundness.iota import binders

HERE = Path(__file__).resolve().parent
# The second pass consumes the first pass's returned term at each of the paired sites.
CALLS = (
    (
        "motive_index",
        1,
        "shifted_idx",
        "idx_ty",
        "for (b, &idx_ty) in index_types_m.iter().enumerate().rev()",
    ),
    ("minor_output", 1, "shifted_p", "out_idx", "for &out_idx in &ctor.output_indices"),
    (
        "minor_output",
        2,
        "shifted_all",
        "shifted_p",
        "for &out_idx in &ctor.output_indices",
    ),
    ("ih_index", 1, "s1", "idx_arg", "for &idx_arg in &rec.index_args"),
    ("ih_index", 2, "s2", "s1", "for &idx_arg in &rec.index_args"),
    (
        "ih_domain",
        1,
        "s1",
        "arg_dom",
        "for (m, &arg_dom) in rec.arg_binders.iter().enumerate().rev()",
    ),
    (
        "ih_domain",
        2,
        "s2",
        "s1",
        "for (m, &arg_dom) in rec.arg_binders.iter().enumerate().rev()",
    ),
    (
        "field_domain",
        1,
        "shifted_field",
        "field_ty",
        "for (j, &field_ty) in ctor.field_types.iter().enumerate().rev()",
    ),
    (
        "tail_index",
        1,
        "shifted_idx",
        "idx_ty",
        "for (b, &idx_ty) in target_index_types.iter().enumerate().rev()",
    ),
)


def builder(src):
    match = re.search(
        r"\nfn build_recursor_type\(.*?^\}", src, re.DOTALL | re.MULTILINE
    )
    if match is None:
        raise ValueError("Missing native recursor type builder")
    return re.sub(r"//[^\n]*", "", match[0])


def calls(body):
    matches = list(
        re.finditer(r"let (\w+) = shift\(arena, (\w+), ([^,;]+), ([^,;]+)\);", body)
    )
    if len(matches) != len(CALLS) or len(re.findall(r"\bshift\s*\(", body)) != len(
        CALLS
    ):
        raise ValueError("Review the complete set of recursor type shifts")
    return matches


def project(src):
    # The direct variable proof checks the wrappers, the binder order and the width definitions.
    binders.project(src)
    body = builder(src)
    spans = binders.scopes(body)
    env = {
        n: (n, []) for n in ["nm", "nc", "nf", "nr", "np", "m", "c", "r", "j", "q", "b"]
    }
    for name in ("extra", "after_j", "m_and_minors"):
        value = re.findall(rf"\blet {name} = ([^;]+);", body)
        if len(value) != 1:
            raise ValueError(f"Review width computation for {name}")
        env[name] = binders.expression(value[0], env)
    code = (HERE / "Sites.lean.in").read_text(encoding="utf-8")
    safety = {}
    for item, m in zip(CALLS, calls(body), strict=True):
        site, step, output, operand, loop = item
        active = [g for start, end, g in spans if start < m.start() < end]
        outer = {
            "motive_index": ["M"],
            "minor_output": ["C"],
            "ih_index": ["C", "Q"],
            "ih_domain": ["C", "Q"],
            "field_domain": ["C"],
            "tail_index": [],
        }[site]
        if (m[1], m[2]) != (output, operand) or active != [*outer, loop]:
            raise ValueError(f"Review {site}/{step} scope, input or output")
        for column, raw in (("C", m[3]), ("A", m[4])):
            tag = f"@@{site.upper()}_{column}{step}@@"
            if code.count(tag) != 1:
                raise ValueError(f"Expected {tag}")
            value, checks = binders.expression(raw, env)
            code = code.replace(tag, value)
            safety.setdefault(site, []).extend(checks)
    for site, checks in safety.items():
        code = code.replace(
            f"@@{site.upper()}_SAFE@@", " ∧ ".join(dict.fromkeys(checks)) or "True"
        )
    # Check which constructor consumes each final shifted term inside the corresponding loop.
    result_uses = {
        "motive_index": ("ty", "Pi", "domain", "shifted_idx"),
        "minor_output": ("codomain", "Apply", "argument", "shifted_all"),
        "ih_index": ("ih", "Apply", "argument", "s2"),
        "ih_domain": ("ih", "Pi", "domain", "s2"),
        "field_domain": ("minor", "Pi", "domain", "shifted_field"),
        "tail_index": ("result", "Pi", "domain", "shifted_idx"),
    }
    for (site, step, *_), m in zip(CALLS, calls(body), strict=True):
        if site in ("minor_output", "ih_index", "ih_domain") and step == 1:
            continue
        enclosing_end = min(end for start, end, _ in spans if start < m.start() < end)
        owner, kind, field, value = result_uses[site]
        use = (
            rf"^\s*{owner} = arena\.insert\(Term::{kind} \{{[^}}]*?\b{field}: {value},"
        )
        if not re.search(use, body[m.end() : enclosing_end]):
            raise ValueError(f"Review {site} shifted term's consumer")
    return code


SITES = tuple(dict.fromkeys(site for site, *_ in CALLS))
AXIOMS = (
    "in_range_one",
    "in_range_two",
    *(site + suffix for site in SITES for suffix in ("_map", "_safe", "_names")),
)


def axiom(name):
    return (
        f"'Omega.IotaFormation.Sites.{name}' depends on axioms: [propext, Quot.sound]"
    )


# Keep every control in the original Rust function and its original source scope.
MUTANTS = (
    (
        "motive_cut",
        "idx_ty, b as u32, m as u32",
        "idx_ty, 0, m as u32",
        ("motive_index",),
    ),
    (
        "minor_params_unshifted",
        "out_idx, nf as u32, extra",
        "out_idx, nf as u32, 0",
        ("minor_output",),
    ),
    (
        "minor_skip_field",
        "shifted_p, 0, nr as u32",
        "shifted_p, 1, nr as u32",
        ("minor_output",),
    ),
    (
        "ih_index_lower_cut",
        "idx_arg, (r + j) as u32, extra",
        "idx_arg, r as u32, extra",
        ("ih_index",),
    ),
    ("ih_index_raise_locals", "s1, r as u32, after_j", "s1, 0, after_j", ("ih_index",)),
    (
        "ih_domain_lower_cut",
        "arg_dom, (m + j) as u32, extra",
        "arg_dom, j as u32, extra",
        ("ih_domain",),
    ),
    (
        "ih_domain_forget_inserted",
        "s1, m as u32, after_j",
        "s1, m as u32, 0",
        ("ih_domain",),
    ),
    ("field_cut", "field_ty, j as u32, extra", "field_ty, 0, extra", ("field_domain",)),
    (
        "tail_index_amount",
        "idx_ty, b as u32, m_and_minors",
        "idx_ty, b as u32, nm as u32",
        ("tail_index",),
    ),
    (
        "forget_previous_hypotheses",
        "((nf - j) + q) as u32",
        "(nf - j) as u32",
        ("ih_index", "ih_domain"),
    ),
)


def check(lean, src, out):
    import subprocess

    out.mkdir(parents=True, exist_ok=True)
    code = project(src)
    (out / "Sites.lean").write_text(code, encoding="utf-8")
    result = subprocess.run(
        [lean, "-o", "Sites.olean", "Sites.lean"],
        cwd=out,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    report = result.stdout + result.stderr
    (out / "Sites.log").write_text(report, encoding="utf-8")
    if result.returncode or report.splitlines() != [axiom(name) for name in AXIOMS]:
        raise RuntimeError(
            f"Unexpected formation shift proof or axiom report:\n{report}"
        )
    start = src.index("\nfn build_recursor_type(")
    stop = src.index("\n}", start) + 2
    body = src[start:stop]

    def mutate(before, after):
        if body.count(before) != 1:
            raise ValueError(f"Review source control {before}")
        return src[:start] + body.replace(before, after) + src[stop:]

    for name, before, after, expected in MUTANTS:
        status, log = binders.run(
            lean, out, "reject_" + name, project(mutate(before, after))
        )
        failed = {
            site
            for site in SITES
            if any(
                line.startswith(f"'Omega.IotaFormation.Sites.{site}_map' ")
                and "sorryAx" in line
                for line in log.splitlines()
            )
        }
        if status == 0 or "error:" not in log or failed != set(expected):
            raise RuntimeError(f"{name} failed outside the expected shifts:\n{log}")
    # Even if a narrowed amount aliases the intended u32 exactly, a wrapping sum must not be justified.
    narrowed = mutate(
        "idx_ty, b as u32, m as u32", "idx_ty, b as u32, (m + 4294967296) as u32"
    )
    status, log = binders.run(lean, out, "reject_narrowing_wrap", project(narrowed))
    if (
        status == 0
        or axiom("motive_index_map") not in log.splitlines()
        or not any(
            line.startswith("'Omega.IotaFormation.Sites.motive_index_safe' ")
            and "sorryAx" in line
            for line in log.splitlines()
        )
    ):
        raise RuntimeError(
            f"Expected lossless arithmetic to distinguish the aliased cast:\n{log}"
        )
    for name, before, after in (
        (
            "discard_first_pass",
            "shift(arena, shifted_p, 0, nr as u32)",
            "shift(arena, out_idx, 0, nr as u32)",
        ),
        ("publish_unshifted_index", "argument: shifted_all,", "argument: out_idx,"),
    ):
        try:
            project(mutate(before, after))
        except ValueError as e:
            if "minor_output" not in str(e):
                raise
            (out / (name + ".log")).write_text(str(e), encoding="utf-8")
        else:
            raise RuntimeError(f"{name} should invalidate the source projection")
    print(
        "Lean checked all nine shift calls in six recursor type contexts, including exact casts, named slots and two-step composition. Eleven arithmetic and two wiring mutations were refused.",
        flush=True,
    )


if __name__ == "__main__":
    import argparse

    from soundness.iota.check import source

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument(
        "--out", type=Path, default=HERE.parents[1] / ".out/iota-formation-sites"
    )
    options = parser.parse_args()
    check(options.lean, source(HERE.parents[1] / ".omega"), options.out)
