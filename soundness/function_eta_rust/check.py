"""Verify the pinned function-eta continuation and its scope."""

import argparse
import re
import subprocess
from pathlib import Path

from soundness.conversion.check import VERUS, one, read, replace, require
from soundness.term_shift.check import annotated as shift_worklist
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def generate(src):
    t = src["typing.rs"]
    raw = one(
        t,
        r"fn enter_heads<'a>\(.*?Ok\(match \(arena.get\(left\), arena.get\(right\)\) \{\n(.*?)^            \}\)",
    )
    starts = list(re.finditer(r"^                (?=\(|_ =>)", raw, re.MULTILINE))
    arms = []
    for i, marker in enumerate(starts):
        arm = raw[
            marker.start() : starts[i + 1].start() if i + 1 < len(starts) else len(raw)
        ].strip()
        pattern, body = arm.split("=>", 1)
        if "Term::Lambda" in pattern and "head(arena" in body:
            arms.append(arm)
        else:
            tags = re.sub(r"\{[^{}]*\}", "{..}", pattern)
            arms.append(tags + "=> Step::Other,")
    if len([arm for arm in arms if "let ty = head(" in arm]) != 2:
        raise ValueError("Review the lambda dispatch")
    cleanup = one(
        t,
        r"Some\(Pending::ConversionScope \{ prefix \}\) => \{(.*?)^                    \}\s*Some\(Pending::Conversion\(work\)\)",
    )
    push = one(
        t,
        r"Some\(Pending::ConversionRight \{ query, shared_sort \}\) => \{\s*value.require_checked\(\);\s*(pending.push\(Pending::ConversionScope \{.*?\}\);)",
    )
    dispatch = one(
        t, r"comparison::Step::Compare \{ query, next \} => \{(.*?)break;\s*\}"
    )
    require(
        t,
        "comparison::Step::Complete(equal) => { value = JudgmentValue::Converted(equal) }",
    )
    helpers = {
        name: one(
            t, rf"^{indent}fn {name}(?:<'a>)?\(.*?-> [^\n]*? (\{{.*?^{indent}\}})"
        )
        for name, indent in (
            ("terms", " " * 8),
            ("head", " " * 8),
            ("compare", " " * 8),
            ("at", " " * 12),
        )
    }
    term = one(src["term.rs"], r"^pub enum Term \{.*?^\}").replace(
        "    #[default]\n", ""
    )
    # The comparison inspects the tag for other constructors and never reads
    # their payload. Represent level vectors by a token for this projection.
    term = term.replace("Vec<Level>", "u64").replace("Sort(Sort)", "Sort(u64)")
    tags = {
        "TERM": term,
        "HEAD": helpers["head"],
        "TERMS": helpers["terms"],
        "AT": helpers["at"],
        "COMPARE": helpers["compare"],
        "ARMS": "\n".join(arms),
        "POP_SCOPE": cleanup,
        "PUSH_SCOPE": push,
        "DISPATCH": dispatch,
    }
    code = (HERE / "Eta.rs.in").read_text(encoding="utf8")
    for k, v in tags.items():
        code = replace(code, "@@" + k + "@@", v)
    return code


def with_verified_shift(compiler, eta):
    remap = shift_worklist(compiler).rstrip()
    if not remap.endswith("}"):
        raise ValueError("Review the end of the shift proof module")
    bridge = (HERE / "Shift.rs.in").read_text(encoding="utf8")
    remap = "mod remap {\n" + remap[:-1] + bridge + "\n}\n}\n"
    eta = replace(
        eta,
        "uninterp spec fn shifted(a:TermHandle,b:TermHandle,cut:u32,amount:u32)->bool;",
        "use remap::shifted;",
    )
    eta = replace(
        eta,
        """#[verifier::external_body]
fn shift(_:&mut TermArena,h:TermHandle,c:u32,n:u32)->(r:TermHandle) ensures shifted(h,r,c,n) {unimplemented!()}""",
        """fn shift(_:&mut TermArena,h:TermHandle,c:u32,n:u32)->(r:TermHandle)
    requires remap::ready(h),c==0,n==1 ensures shifted(h,r,c,n) {remap::run(h,c,n)}""",
    )
    eta = replace(
        eta,
        "fn enter(arena:",
        """spec fn can_lift(c:Context,q:Query)->bool {
    if node(whnf(c.sg,q.shared_type,q.retained)) is Pi {
        match (node(q.terms.left),node(q.terms.right)) {
            (Term::Lambda{..},Term::Lambda{..})=>true,
            (Term::Lambda{..},_)=>remap::ready(q.terms.right),
            (_,Term::Lambda{..})=>remap::ready(q.terms.left),
            _=>true
        }
    } else {true}
}
fn enter(arena:""",
    )
    eta = replace(
        eta,
        "ensures r is Ok ==> child_ok(",
        "requires can_lift(*old(context),query)\n    ensures r is Ok ==> child_ok(",
    )
    eta = replace(
        eta,
        "requires eligible(node(query.terms.left),node(query.terms.right))",
        "requires eligible(node(query.terms.left),node(query.terms.right)),can_lift(*old(context),query)",
    )
    return remap + eta


def check(verus, compiler, out):
    if VERUS not in subprocess.check_output([verus, "--version"], text=True):
        raise ValueError("Unexpected Verus")
    src = read(compiler)
    verify_case(verus, out, "eta", generate(src))
    bound = with_verified_shift(compiler, generate(src))
    verify_case(verus, out, "eta_with_shift", bound)
    verify_case(
        verus,
        out,
        "shift_binder_depth",
        replace(
            bound,
            "let d=child_scope(shift_amount,scope, binders);",
            "let d=child_scope(shift_amount,scope, 0);",
        ),
        "precondition not satisfied",
    )
    for name, region, old, new, reason in CONTROLS:
        changed = dict(src)
        text = src["typing.rs"]
        if region == "heads":
            left, body = text.split("fn enter_heads<'a>(", 1)
            middle, right = body.split("impl<'a> Work<'a>", 1)
            text = (
                left
                + "fn enter_heads<'a>("
                + replace(middle, old, new)
                + "impl<'a> Work<'a>"
                + right
            )
        else:
            text = replace(text, old, new)
        changed["typing.rs"] = text
        verify_case(verus, out, name, generate(changed), reason)
    print(
        f"Verified function eta dispatch, scope, and the shift worklist. Rejected {len(CONTROLS)} frame changes and one shift change."
    )


CONTROLS = (
    (
        "pair_before_eta",
        "heads",
        "(Term::Pair { first, second }, _) =>",
        "(Term::Pair { first, second }, _) if false =>",
        "child_ok(",
    ),
    (
        "both_reversed",
        "heads",
        "terms(lb, rb).at(codomain, retained)",
        "terms(rb, lb).at(codomain, retained)",
        "child_ok(",
    ),
    (
        "right_uses_itself",
        "heads",
        "(_, Term::Lambda { body, .. }) => (body, left),",
        "(_, Term::Lambda { body, .. }) => (body, right),",
        "child_ok(",
    ),
    (
        "left_uses_itself",
        "heads",
        "(Term::Lambda { body, .. }, _) => (body, right),",
        "(Term::Lambda { body, .. }, _) => (body, left),",
        "child_ok(",
    ),
    (
        "wrong_lift_cutoff",
        "heads",
        "shift(arena, other, 0, 1)",
        "shift(arena, other, 1, 1)",
        "child_ok(",
    ),
    (
        "wrong_lift_amount",
        "heads",
        "shift(arena, other, 0, 1)",
        "shift(arena, other, 0, 2)",
        "child_ok(",
    ),
    (
        "not_fresh",
        "heads",
        "arena.insert(Term::Variable(0))",
        "arena.insert(Term::Variable(1))",
        "child_ok(",
    ),
    (
        "wrong_application",
        "heads",
        "function: lifted,\n                                argument: fresh,",
        "function: fresh,\n                                argument: lifted,",
        "child_ok(",
    ),
    (
        "wrong_codomain",
        "heads",
        "terms(body, applied).at(codomain, retained)",
        "terms(body, applied).at(domain, retained)",
        "child_ok(",
    ),
    (
        "discard_policy",
        "heads",
        "terms(body, applied).at(codomain, retained)",
        "terms(body, applied).at(codomain, 0)",
        "child_ok(",
    ),
    (
        "wrong_telescope",
        "heads",
        "context.bindings.push(domain);\n                            let lifted",
        "context.bindings.push(codomain);\n                            let lifted",
        "child_ok(",
    ),
    (
        "accept_wrong_shared_head",
        "heads",
        "compare(terms(lb, rb).at(codomain, retained), None)\n                        }\n                        _ => Step::Complete(false)",
        "compare(terms(lb, rb).at(codomain, retained), None)\n                        }\n                        _ => Step::Complete(true)",
        "child_ok(",
    ),
    (
        "wrong_scope_restore",
        "typing",
        "context.bindings.truncate(prefix);\n                        value = JudgmentValue::Converted(equal);",
        "context.bindings.truncate(0);\n                        value = JudgmentValue::Converted(equal);",
        "final(context).bindings@",
    ),
)
if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--verus", required=True, type=Path)
    p.add_argument("--out", type=Path, default=ROOT / ".out/function-eta-rust")
    args = p.parse_args()
    check(args.verus.resolve(), ROOT / ".omega", args.out)
