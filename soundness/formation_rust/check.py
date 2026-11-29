"""Verify the Pi and Sigma frames of the Rust inference driver."""

import argparse
import subprocess
from pathlib import Path

from soundness.closure.check_rust import exact, unique
from soundness.level_substitution.check import annotated as cloning
from soundness.levels.check_rust import (
    ROOT,
    SOURCE,
    VERUS,
    replace_once,
    reviewed_source,
)
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
TYPING = SOURCE.replace("term.rs", "typing.rs")
TYPING_BLOB = "99ef6a0c808e3b5e069b835c683835b50e700ef7"


def generate(typing, term, clone_body, mutation=None):
    dispatch = unique(
        typing,
        r"Operation::Infer\(term\) => JudgmentValue::Inferred\(match arena.get\(term\) \{\s*"
        r"(Term::Pi .*?)\s*Term::Squash \{ ty \} =>",
    )
    domain, read, finish = unique(
        typing,
        r"Some\(frame\) => \{\s*let mut inferred = value.require_inferred\(\);\s*match frame \{\s*"
        r"Pending::FormationDomain \{\s*formation,\s*domain,\s*codomain,\s*\} => \{(.*?)break;\s*\}\s*"
        r"Pending::FormationCodomain \{\s*formation,\s*codomain,\s*domain_sort,\s*prefix,\s*\} => \{\s*"
        r"(let codomain_sort =\s*.*?;)(.*?)\}\s*Pending::Layer",
    )
    exact(
        typing,
        "match pending.pop() { Some(Pending::RememberInference { scope, term }) =>",
    )
    exact(
        typing, "value = JudgmentValue::Inferred(inferred); } None => return Ok(value),"
    )
    exact(
        typing,
        "drive(arena, context, Operation::Infer(term), budget).map(JudgmentValue::require_inferred)",
    )
    exact(
        typing,
        "let node = arena.get(term); match node { Term::Pi { .. } | Term::Sigma { .. }",
    )
    exact(
        typing, "Term::IdElim { .. } => judgments::infer(arena, context, term, budget),"
    )

    sort_check = unique(
        typing, r"fn inferred_sort\(.*?Result<Sort, CoreError> (\{.*?^\})"
    )
    levels = (HERE.parent / "levels/obligations.rs.in").read_text(encoding="utf8")
    levels = levels[
        levels.index("pub open spec fn denotation") : levels.index(
            "fn closed_successor"
        )
    ]
    maximum = unique(
        term, r"pub fn maximum\(self, other: Level\) -> Level (\{.*?^        \})"
    )
    levels = replace_once(levels, "@@MAXIMUM_BODY@@", maximum)
    code = (HERE / "Frames.rs.in").read_text(encoding="utf8")
    pi, sigma = unique(
        dispatch, r"^(Term::Pi .*?continue;\s*\})\s*(Term::Sigma .*?continue;\s*\})$"
    )
    domain = replace_once(
        domain, "let prefix =", "let ghost first=domain_sort;\nlet prefix ="
    )
    fragments = {
        "SORT": unique(term, r"^(pub enum Sort \{.*?^\})"),
        "UNIVERSES": levels,
        "CLONE": clone_body,
        "LEVEL": unique(term, r"pub fn level\(&self\) -> Level \{(.*?)^    \}"),
        "FRAME_FIELDS": unique(
            typing,
            r"\n        (FormationDomain \{.*?FormationCodomain \{.*?\},)\s*Layer \{",
        ),
        "PI_DISPATCH": replace_once(pi, "continue;", ""),
        "SIGMA_DISPATCH": replace_once(sigma, "continue;", ""),
        "DOMAIN": domain,
        "READ_CODOMAIN": read,
        "FINISH": finish,
        "FORMATION": unique(typing, r"    (enum Formation \{.*?^    \})"),
        "INFERRED_SORT": sort_check,
    }
    if mutation:
        site, old, new = mutation
        fragments[site] = replace_once(fragments[site], old, new)
    for tag, value in fragments.items():
        code = replace_once(code, "@@" + tag + "@@", value.replace("TermHandle", "H"))
    return code


def check(verus, compiler, out):
    term = reviewed_source(compiler)
    for args in (
        ["rev-parse", "HEAD:" + TYPING],
        ["hash-object", "--path", TYPING, TYPING],
    ):
        if (
            subprocess.check_output(["git", "-C", compiler, *args], text=True).strip()
            != TYPING_BLOB
        ):
            raise ValueError("Review the Rust typing driver")
    version = subprocess.check_output([verus, "--version"], text=True)
    if VERUS not in version:
        raise ValueError("Unexpected Verus version")
    typing = (compiler / TYPING).read_text(encoding="utf8")
    clone_body = unique(cloning(compiler), r"verus! \{(.*)\}\s*$")
    verify_case(verus, out, "formation", generate(typing, term, clone_body))
    for name, site, old, new, reason in CONTROLS:
        code = generate(typing, term, clone_body, (site, old, new))
        verify_case(verus, out, name, code, reason)
    print(f"Verified Pi and Sigma formation and rejected {len(CONTROLS)} controls.")


CONTROLS = (
    (
        "dispatch_sigma_as_pi",
        "SIGMA_DISPATCH",
        "formation: Formation::Sigma,",
        "formation: Formation::Pi,",
        "correct_result(t,d,c",
    ),
    (
        "schedule_wrong_domain",
        "PI_DISPATCH",
        "current = Operation::Infer(domain);",
        "current = Operation::Infer(codomain);",
        "assert(has_sort(",
    ),
    (
        "extend_with_codomain",
        "DOMAIN",
        "context.bindings.push(domain);",
        "context.bindings.push(codomain);",
        "assert(has_sort(",
    ),
    (
        "schedule_wrong_body",
        "DOMAIN",
        "current = Operation::Infer(codomain);",
        "current = Operation::Infer(domain);",
        "assert(has_sort(",
    ),
    (
        "clear_caller_bindings",
        "FINISH",
        "context.bindings.truncate(prefix);",
        "context.bindings.truncate(0);",
        "final(context).bindings@",
    ),
    (
        "normalize_subject",
        "INFERRED_SORT",
        "context.signature(), inferred, budget",
        "context.signature(), term, budget",
        "form(normal(context.sg,inferred))",
    ),
    (
        "pi_uses_domain_kind",
        "FINISH",
        "Formation::Pi => match codomain_sort",
        "Formation::Pi => match domain_sort",
        "correct_result(t,d,c",
    ),
    (
        "sigma_uses_one_strict",
        "FINISH",
        "(Sort::Strict(_), Sort::Strict(_)) =>",
        "(Sort::Strict(_), _) =>",
        "correct_result(t,d,c",
    ),
    (
        "discard_domain_level",
        "FINISH",
        "domain_sort.level().maximum(codomain_sort.level())",
        "codomain_sort.level().maximum(codomain_sort.level())",
        "correct_result(t,d,c",
    ),
    (
        "discard_codomain_level",
        "FINISH",
        "domain_sort.level().maximum(codomain_sort.level())",
        "domain_sort.level().maximum(domain_sort.level())",
        "correct_result(t,d,c",
    ),
    (
        "closed_minimum",
        "UNIVERSES",
        "left.max(right)",
        "left.min(right)",
        "nat_max(denotation(&self",
    ),
)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", required=True, type=Path)
    parser.add_argument("--out", type=Path, default=ROOT / ".out/formation-rust")
    args = parser.parse_args()
    check(args.verus.resolve(), ROOT / ".omega", args.out)
