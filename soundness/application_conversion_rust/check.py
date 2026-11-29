"""Verify the source-bound application branch of neutral comparison."""

import argparse
import re
import subprocess
from pathlib import Path

from soundness.conversion.check import VERUS, one, read, replace
from soundness.function_eta_rust.check import generate as eta
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def generate(sources, helpers):
    src = sources["typing.rs"]
    raw = one(
        src,
        r"fn enter_heads<'a>\(.*?Ok\(match \(arena.get\(left\), arena.get\(right\)\) \{\n(.*?)^            \}\)",
    )
    starts = list(re.finditer(r"^                (?=\(|_ =>)", raw, re.MULTILINE))
    arms = []
    for i, marker in enumerate(starts):
        arm = raw[
            marker.start() : starts[i + 1].start() if i + 1 < len(starts) else len(raw)
        ].strip()
        tag, _action = arm.split("=>", 1)
        if tag.count("Term::Apply {") == 2:
            arms.append(arm)
        else:
            arms.append(re.sub(r"\{[^{}]*\}", "{..}", tag) + "=> Step::Other,")
    if sum("Work::FunctionType" in arm for arm in arms) != 1:
        raise ValueError("Review Apply/Apply dispatch")
    func = one(
        src,
        r"Self::FunctionType \{\s*functions,\s*arguments,\s*retained,\s*\} => \{(.*?)^                    \}\s*Self::ProjectionType",
    )
    then = one(
        src,
        r"Self::ThenCompare\(query\) => \{(.*?)^                    \}\s*Self::PairFirst",
    )
    # Reuse the term-tag projection and checked Rust helper signatures from function eta.
    term = one(helpers, r"(#\[derive\(Clone,Copy\)\]\s*pub enum Term \{.*?^\})")
    helper = one(helpers, r"(impl TermArena \{.*?fn terms\(.*?^impl Terms \{.*?^\})")
    helper = (
        helper[: helper.index("#[verifier::external_body]\nfn shift(")]
        + helper[helper.index("fn head(arena:") :]
    )
    cleanup = one(
        src,
        r"Some\(Pending::ConversionScope \{ prefix \}\) => \{(.*?)^                    \}\s*Some\(Pending::Conversion\(work\)\)",
    )
    push = one(
        src,
        r"Some\(Pending::ConversionRight \{ query, shared_sort \}\) => \{\s*value.require_checked\(\);\s*(pending.push\(Pending::ConversionScope \{.*?\}\);)",
    )
    code = (HERE / "Application.rs.in").read_text(encoding="utf8")
    pieces = {
        "TERM": term,
        "HELPERS": helper,
        "APP_ARM": "\n".join(arms),
        "INFER": one(
            src,
            r"^        fn infer\(term: TermHandle, next: Work<'_>\) -> Step<'_> (\{.*?^        \})",
        ),
        "COMPARE": one(
            src,
            r"^        fn compare<'a>\(query: Query<'a>, next: Option<Work<'a>>\) -> Step<'a> (\{.*?^        \})",
        ),
        "FUNCTION": func.replace("Self::", "Work::"),
        "THEN": then,
        "DRIVE_INFER": one(
            src, r"comparison::Step::Infer \{ term, next \} => \{(.*?)break;\s*\}"
        ),
        "DRIVE_COMPLETE": one(
            src,
            r"comparison::Step::Complete\(equal\) => \{(.*?)^                            \}",
        ).replace("JudgmentValue::", "Value::"),
        "DISPATCH": one(
            src, r"comparison::Step::Compare \{ query, next \} => \{(.*?)break;\s*\}"
        ).replace("comparison::", ""),
        "POP_SCOPE": cleanup.replace("JudgmentValue::", "Value::"),
        "PUSH_SCOPE": push,
    }
    for k, s in pieces.items():
        code = replace(code, "@@" + k + "@@", s)
    return code


def check(verus, compiler, out):
    if VERUS not in subprocess.check_output([verus, "--version"], text=True):
        raise ValueError("Unexpected Verus version")
    src = read(compiler)
    # The source mutants target the dispatcher and leave these shared helper definitions intact.
    helpers = eta(src)
    verify_case(verus, out, "application", generate(src, helpers))
    for name, site, old, new, reason in CONTROLS:
        changed = dict(src)
        before, region, after = split_site(src["typing.rs"], site)
        changed["typing.rs"] = before + replace(region, old, new) + after
        verify_case(verus, out, name, generate(changed, helpers), reason)
    print(
        f"Verified neutral application comparison and rejected {len(CONTROLS)} controls."
    )


def split_site(source, site):
    begin, end = {
        "entry": ("fn enter_heads<'a>(", "impl<'a> Work<'a>"),
        "type": ("Self::FunctionType {", "Self::ProjectionType {"),
        "then": ("Self::ThenCompare(query) =>", "Self::PairFirst {"),
        "drive_infer": (
            "comparison::Step::Infer { term, next } =>",
            "comparison::Step::Compare { query, next } =>",
        ),
        "complete": (
            "comparison::Step::Complete(equal) =>",
            "Some(Pending::CheckScope { prefix }) =>",
        ),
        "dispatch": (
            "comparison::Step::Compare { query, next } =>",
            "comparison::Step::Complete(equal) =>",
        ),
        "scope": (
            "Some(Pending::ConversionScope { prefix }) =>",
            "Some(Pending::Conversion(work))",
        ),
    }[site]
    first = source.index(begin)
    last = source.index(end, first + len(begin))
    if site == "entry":
        first = source.index("function: lf,", first, last)
        last = source.index("(Term::Fst { pair: left }", first, last)
    return source[:first], source[first:last], source[last:]


CONTROLS = (
    (
        "infer_another_handle",
        "drive_infer",
        "Operation::Infer(term)",
        "Operation::Infer(0)",
        "ensures r==Operation::Infer(term)",
    ),
    (
        "invert_returned_answer",
        "complete",
        "JudgmentValue::Converted(equal)",
        "JudgmentValue::Converted(!equal)",
        "ensures r==Value::Converted(equal)",
    ),
    (
        "infer_right_function",
        "entry",
        "                    lf,\n                    Work::FunctionType",
        "                    rf,\n                    Work::FunctionType",
        "ensures applied(q,s)",
    ),
    (
        "swapped_arguments",
        "entry",
        "arguments: terms(la, ra)",
        "arguments: terms(ra, la)",
        "ensures applied(q,s)",
    ),
    (
        "duplicated_function",
        "entry",
        "functions: terms(lf, rf)",
        "functions: terms(lf, lf)",
        "ensures applied(q,s)",
    ),
    (
        "wrong_head_subject",
        "type",
        "context, function_type, budget",
        "context, functions.left, budget",
        "ensures r is Ok ==> exact(",
    ),
    (
        "ignore_retention",
        "type",
        "budget, retained)?",
        "budget, 0)?",
        "ensures r is Ok ==> exact(",
    ),
    (
        "wrong_argument_domain",
        "type",
        "arguments.at(domain, retained)",
        "arguments.at(function_type, retained)",
        "ensures r is Ok ==> exact(",
    ),
    (
        "normalized_function_type",
        "type",
        "functions.at(function_type, retained)",
        "functions.at(type_head, retained)",
        "ensures r is Ok ==> exact(",
    ),
    (
        "functions_before_arguments",
        "type",
        (
            "arguments.at(domain, retained),\n"
            "                                Some(Self::ThenCompare(functions.at(function_type, retained)))"
        ),
        (
            "functions.at(function_type, retained),\n"
            "                                Some(Self::ThenCompare(arguments.at(domain, retained)))"
        ),
        "ensures r is Ok ==> exact(",
    ),
    (
        "skip_function_after_success",
        "then",
        "compare(query, None)",
        "Step::Complete(true)",
        "assert(audit.events@.skip",
    ),
    (
        "run_function_after_failure",
        "then",
        "Step::Complete(false)",
        "compare(query, None)",
        "assert(audit.events@.skip",
    ),
    (
        "accept_nonfunction",
        "type",
        "_ => Step::Complete(false)",
        "_ => Step::Complete(true)",
        "ensures r is Ok ==> exact(",
    ),
    (
        "lose_continuation",
        "dispatch",
        "pending.push(Pending::Conversion(next));",
        "let _ = next;",
        "ensures r==Operation::Convert",
    ),
    (
        "erase_scope",
        "scope",
        "context.bindings.truncate(prefix);",
        "context.bindings.truncate(0);",
        "final(context).bindings@",
    ),
)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", required=True, type=Path)
    parser.add_argument(
        "--out", type=Path, default=ROOT / ".out/application-conversion"
    )
    args = parser.parse_args()
    check(args.verus.resolve(), ROOT / ".omega", args.out)
