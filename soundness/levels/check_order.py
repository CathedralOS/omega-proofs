"""Connect the universe-order decision to the symbolic level denotation."""
from pathlib import Path
import re
import subprocess

from soundness.levels.check_equality import RUST, normalizer_with_valid_map
from soundness.levels.check_rust import HERE, reviewed_source, replace_once, unique_match
from soundness.verus_run import verify_case


def check(verus, compiler, out):
    rust = reviewed_source(compiler)
    body = unique_match(rust, r"fn level_leq\(left: &Level, right: &Level\) -> bool \{(.*?)^    \}")
    tokens = " ".join(body.split())
    parsed = re.fullmatch(
        r"let left = normal_form\(left\); let right = normal_form\(right\); "
        r"let floor = \|form: &NormalLevel\| \{ (form.constant\s*\.max\((form.offsets.values\(\).copied\(\).max\(\).unwrap_or\(0\))\)) \}; "
        r"(floor\(&left\) <= floor\(&right\) && (left.offsets.iter\(\).all\(\|\(param, &left_offset\)\| \{ "
        r"(right\s*\.offsets\s*\.get\(param\)\s*\.is_some_and\(\|&right_offset\| left_offset <= right_offset\)) \}\)))",
        tokens)
    if not parsed:
        raise ValueError("Review the changed universe-order implementation")
    floor, greatest, result, all_offsets, lookup = parsed.groups()
    # The model gives the iterator and the comparison names to snapshot them.
    # Inline the actual Option method for Verus, specializing its callback.
    sysroot = Path(subprocess.check_output(["rustc", "+" + RUST, "--print", "sysroot"], text=True).strip())
    option = (sysroot / "lib/rustlib/src/rust/library/core/src/option.rs").read_text(encoding="utf-8")
    branches = unique_match(option, r"pub const fn is_some_and\([^\n]+ \{\s*(match self \{\s*None => false,\s*Some\(x\) => f\(x\),\s*\})\s*\}")
    operand, callback = lookup.split(".is_some_and(")
    expression = callback.removeprefix("|&right_offset| ").removesuffix(")")
    lookup = branches.replace("match self", "match " + operand).replace("Some(x) => f(x)",
        "Some(right_offset) => " + expression.replace("left_offset", "*left_offset").replace("right_offset", "*right_offset"))
    result = result.replace("floor(&left)", "l").replace("floor(&right)", "r")
    template = (HERE / "order.rs.in").read_text(encoding="utf-8")
    for token, expression in [("GREATEST", greatest), ("FLOOR", floor.replace(greatest, "greatest(form)")),
                              ("DECISION", result.replace(all_offsets, "ordered_offsets(&left,&right)")),
                              ("LOOKUP", lookup)]:
        template = replace_once(template, "@@" + token + "@@", expression)
    code = normalizer_with_valid_map() + "\n" + template
    verify_case(verus, out, "universe_order", code)
    for name, old, new, diagnostic in [
        ("ignore_floor", "l <= r &&", "true &&", "postcondition not satisfied"),
        ("ignore_parameters", "&& ordered_offsets(&left,&right)", "&& true", "assertion failed"),
        ("lookup_parameter_zero", ".get(param)", ".get(&0u32)", "unable to prove post-condition of closure"),
    ]:
        verify_case(verus, out, name, replace_once(code, old, new), diagnostic)
