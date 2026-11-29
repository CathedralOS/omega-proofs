"""Check the paired term-graph walk against equality of its unfolded ordered trees."""

import hashlib
import os
from pathlib import Path
import re
import subprocess

from soundness.levels.check_equality import RUST
from soundness.levels.check_rust import replace_once, unique_match
from soundness.reduction.check_focus import KERNEL, slots, term_layout
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent

# Recognize the complete control flow. Every captured expression is copied into
# the checked loop. Unknown edits to the iterator or statement sequence refuse.
LOOP = """{
    if @ROOT_TEST@ { return @ROOT_RESULT@; }
    let mut pending = @PENDING@;
    let mut complete = @SET@;
    while let Some((l, r)) = @POP@ {
        if @SEEN@ { continue; }
        let left_node = @LEFT_NODE@;
        let right_node = @RIGHT_NODE@;
        if @MISMATCH@ { return @MISMATCH_RESULT@; }
        for ((lc, _), (rc, _)) in left_node.subterms().iter().zip(right_node.subterms().iter()).rev() {
            if @CHILD_TEST@ { @PUSH@; }
        }
    }
    @SUCCESS@
}"""


def loop_expressions(term):
    body = unique_match(term, r"fn structurally_equal_dag\(&self, left: TermHandle, right: TermHandle\) -> bool (\{.*?^    \})")
    tokens = re.split(r"@([A-Z_]+)@", re.sub(r"\s+", "", LOOP))
    pattern = "".join("(.+?)" if n % 2 else re.escape(token) for n, token in enumerate(tokens))
    match = re.fullmatch(pattern, re.sub(r"\s+", "", body))
    if not match:
        raise ValueError("Unsupported structural equality control flow")
    return dict(zip(tokens[1::2], match.groups()))


def children_from_expansion(expanded, layout):
    body = unique_match(expanded, r"^        pub\(crate\) fn subterms\(&self\) -> Subterms \{(.*?)^        \}")
    arm = re.compile(r"Term::(\w+)\s*\{\s*([\w,\s]+)\}\s*=>\s*slots\.extend\(\[(.*?)\]\),", re.S)
    children = []
    for kind, fields, values in arm.findall(body):
        ordered = re.findall(r"\(\*(\w+),\s*\d+\)", values)
        if re.sub(r"\(\*\w+,\s*\d+\)|\s|,", "", values) or not ordered:
            raise ValueError(f"Unknown child expression in {kind}")
        children.append((kind, f"Term::{kind} {{ {fields.strip()} }} => vec![" +
                         ", ".join("*" + name for name in ordered) + "],"))
    expected = ("letmutslots=Subterms::new();matchself{"
                "Term::Dummy|Term::Variable(_)|Term::Sort(_)|Term::Two|Term::TwoZero|"
                "Term::TwoOne|Term::Empty|Term::Constant{..}=>{}}slots")
    if [k for k, _ in children] != list(layout) or re.sub(r"\s+", "", arm.sub("", body)) != expected:
        raise ValueError("Unsupported child layout expansion")
    return "\n".join(row for _, row in children)


def prepare(compiler, expanded):
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf-8")
    # The vector view below reads the occupied prefix exactly once, in order.
    # Re-examine the array/iterator adapter if its reviewed implementation changes.
    adapter = unique_match(term, r"^(pub\(crate\) const MAX_SUBTERMS: usize = \d+;.*?^impl Subterms \{.*?^\})")
    if hashlib.sha256(adapter.encode()).hexdigest() != "406bf1e22cadfdd2a0cdd5784a75d6a7eb51bec0e8bd0b0e12ffaa7aaa56f780":
        raise ValueError("The child-slot array or its iterator needs review")
    enum, layout = term_layout(compiler)
    payload = unique_match(expanded, r"^        fn payloads_equal\(&self, other: &Term\) -> bool (\{.*?^        \})")
    expression = "left == right && left_levels == right_levels"
    payload = replace_once(payload, expression, "let same = " + expression + ";\n"
                           "                    if same { assert(left_levels@ =~= right_levels@); } same")
    inputs = loop_expressions(term)
    inputs.update(TERM=enum, SLOTS=slots(layout), CHILDREN=children_from_expansion(expanded, layout), PAYLOAD=payload,
                  COMPOUNDS="\n".join(f"Term::{kind} {{ .. }} => Label::Compound({n}),"
                                      for n, kind in enumerate(layout)))
    code = (HERE / "dag.rs.in").read_text(encoding="utf-8")
    for key, value in inputs.items():
        code = replace_once(code, "@@" + key + "@@", value)
    if "@@" in code:
        raise ValueError("Unexpanded verifier input")
    return code


def check(verus, compiler, out):
    env = dict(os.environ, RUSTC_BOOTSTRAP="1", RUSTUP_TOOLCHAIN=RUST)
    expanded = subprocess.check_output(
        ["mbx", "rustc", "-p", "mathematical-kernel", "--lib", "--", "-Zunpretty=expanded"],
        env=env, cwd=compiler, encoding="utf-8")
    code = prepare(compiler, expanded)
    verify_case(verus, out, "structural_equality", code)
    controls = [
        ("wrong_handle_shortcut", "if left==right {return true;}", "if left!=right {return true;}", "postcondition not satisfied"),
        ("ignore_constant_levels", "left == right && left_levels == right_levels", "left == right", "assertion failed"),
        ("wrong_visited_pair", "complete.insert((l,r))", "complete.insert((l,l))", "assertion failed"),
        ("crossed_child_slots", "let rc=right_slots[n];", "let rc=right_slots[right_slots.len()-1-n];", "assertion failed"),
    ]
    for name, old, new, error in controls:
        verify_case(verus, out, name, replace_once(code, old, new), error)
