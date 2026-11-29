"""Instantiate the native block occurrence walk on live generational rows."""

from pathlib import Path

from soundness.closure.check_rust import read_sources
from soundness.inductive.check import RUST, occurrence_parts
from soundness.levels.check_rust import replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def project(compiler, mutation=None):
    # The packed set key represents Rust's two-field Hash and PartialEq.
    read_sources(compiler)
    source = (compiler / RUST).read_text(encoding="utf8")
    if mutation:
        source = replace_once(source, *mutation)
    parts = occurrence_parts(source)
    parts["START"] = replace_once(
        parts["START"], "HashSet::new()", "std::collections::HashSet::<u64>::new()"
    )
    parts["CHILDREN"] = parts["CHILDREN"].replace(
        "append_children(&mut pending,term)", "append_children(&mut pending,node)"
    )
    code = (HERE / "occurrence.rs.in").read_text(encoding="utf8")
    for name, value in parts.items():
        code = replace_once(code, "@@" + name + "@@", value)
    return "\nmod block_occurrence {use super::*;verus! {\n" + code + "\n}}\n"


def controls(verus, compiler, program, out):
    original = project(compiler)
    for label, before, after in (
        (
            "omit_first_family",
            "*declaration >= base && *declaration < end",
            "*declaration > base && *declaration < end",
        ),
        (
            "omit_nested_children",
            "pending.extend(node.subterms().iter().map(|(child, _)| child));",
            "pending.clear();",
        ),
    ):
        changed = replace_once(program, original, project(compiler, (before, after)))
        verify_case(
            verus,
            out,
            label,
            changed,
            "assertion failed",
            module="block_occurrence",
            function="contains_any_inductive",
        )
