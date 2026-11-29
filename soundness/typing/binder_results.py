"""Project the two ordinary binder result allocations from the production driver."""

import re
from pathlib import Path

from soundness.application.check import change, one
from soundness.ground.declarations import KERNEL
from soundness.ground.product_frames import exact
from soundness.receiver.example import run_example
from soundness.verus_run import verify_case


def code(typing, term):
    row = one(
        typing,
        r"Pending::LambdaBody \{ domain, prefix \} => \{\s*context\.bindings\.truncate\(prefix\);\s*"
        r"inferred = arena\.insert\((Term::Pi\s*\{[^}]+\})\);",
    )
    sort = one(typing, r"Formation::Pi => match codomain_sort \{([^}]+)\},")
    maximum = one(
        term,
        r"\(Level::Constant\(left\), Level::Constant\(right\)\) => Level::Constant\(([^\n]+)\),",
    )
    for fragment in (
        "let head = weak_head_normalize(arena, context.signature(), inferred, budget)?; match arena.get(head) { Term::Sort(sort) => Ok(sort),",
        "let level = domain_sort.level().maximum(codomain_sort.level());",
    ):
        exact(typing, fragment)
    finish = typing.split(
        "let level = domain_sort.level().maximum(codomain_sort.level());", 1
    )[1]
    exact(
        finish.split("Pending::Layer", 1)[0],
        "inferred = arena.insert(Term::Sort(sort));",
    )
    result = Path(__file__).with_suffix(".rs.in").read_text(encoding="utf8")
    for key, operation in (("LAMBDA_ROW", row), ("MAX", maximum), ("PI_SORT", sort)):
        result = change(result, "@@" + key + "@@", operation)
    return result


def sources(compiler):
    return [
        (compiler / KERNEL / file).read_text(encoding="utf8")
        for file in ("typing.rs", "term.rs")
    ]


def attach(program, compiler):
    return (
        program
        + "\nmod binder_results { use super::*; verus! {\n"
        + code(*sources(compiler))
        + "\n}}\n"
    )


def controls(verus, compiler, program, out):
    typing, term = sources(compiler)
    good = code(typing, term)
    changed_row = re.sub(
        r"(Pending::LambdaBody \{ domain, prefix \} => \{[^}]+codomain: )inferred",
        r"\g<1>domain",
        typing,
        count=1,
    )
    if changed_row == typing:
        raise ValueError("Missing lambda result row")
    for name, projected, goal, function in (
        (
            "repeat_domain",
            code(changed_row, term),
            "read(&final(arena).terms,h)",
            "finish_lambda",
        ),
        (
            "discard_domain_level",
            code(
                typing,
                change(
                    term, "Level::Constant(left.max(right))", "Level::Constant(right)"
                ),
            ),
            "literal(&domain_sort)",
            "finish_pi",
        ),
    ):
        verify_case(
            verus,
            out,
            name,
            change(program, good, projected),
            goal,
            module="binder_results",
            function=function,
        )
    run_example(compiler, out, "binder_result_handles")
