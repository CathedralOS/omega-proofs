"""Verify public conversion through its first dependent Pi/Sigma child request."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))

from soundness.conversion.check import VERUS, one, read, replace, require
from soundness.conversion_heads.check import generated as heads
from soundness.levels.check_equality import equality_source
from soundness.verus_run import verify_case


def generated(src, equality):
    typing = src["typing.rs"]
    require(typing, """let Query { terms: Terms { left, right }, shared_type, retained, } = query;
        Ok(match (arena.get(left), arena.get(right)) {""")
    raw = one(typing, r"fn enter_heads<'a>\(.*?Ok\(match \(arena.get\(left\), arena.get\(right\)\) \{\n(.*?)^            \}\)")
    starts = list(re.finditer(r"^                (?=\(|_ =>)", raw, re.M))
    matches = []
    binders = 0
    for i, start in enumerate(starts):
        arm = raw[start.start():starts[i+1].start() if i+1 < len(starts) else len(raw)].strip()
        pattern, action = arm.split("=>", 1)
        pattern = pattern.strip().replace("Term::", "HeadTerm::")
        if "TypeTail::Binders" in action:
            binders += 1
            # Keep every field binding and the actual type_comparison call.
            action = "Some(" + action.strip().removesuffix(",") + ")"
        else:
            pattern = re.sub(r"\{[^{}]*\}", "{..}", pattern)
            action = "None"
        matches.append(f"{pattern} => {action},")
    if binders != 1 or matches[-1] != "_ => None,":
        raise ValueError("review enter_heads arm structure")
    def helper(name):
        return one(typing, rf"^        fn {name}\(.*? -> [^\n]+? (\{{.*?^        \}})")

    dispatch = one(typing, r"Some\(Pending::Conversion\(work\)\) => \{\s*match work.resume\(arena, &mut context, value, budget\)\? \{\s*comparison::Step::Infer \{ term, next \} => \{\s*(.*?)\s*break;\s*\}")
    require(typing, "fn expand_all(_: u32) -> bool { false }")
    comparison = replace(helper("type_comparison"), "infer(", "schedule_infer(")
    template = (HERE / "Binder.rs.in").read_text(encoding="utf8")
    for key, value in (
        ("TERMS", helper("terms")), ("INFER", helper("infer").replace("Step::", "Request::")),
        ("TYPE_COMPARISON", comparison.replace("&expand_all", "0")),
        ("SELECT", "\n".join(matches)), ("DISPATCH", dispatch.replace("comparison::Work::", "Work::")),
    ):
        template = replace(template, "@@" + key + "@@", value)

    code = heads(src, equality)
    code = replace(code, "enum Step { Complete(bool), Delegated(Query) }",
        """enum Step { Complete(bool), Delegated(Query), Binder(Query,Request),
            OriginalShortcut, ReducedShortcut(Query) }""")
    code = replace(code, "Ok(Step::Delegated(next))=>next==q && may_delegate(context,q),",
        """Ok(Step::Delegated(next))=>next==q && may_delegate(context,q) && !is_binder_query(q),
            Ok(Step::Binder(next,w))=>next==q && exact_binder(next,w),
            Ok(Step::OriginalShortcut)|Ok(Step::ReducedShortcut(_))=>false,""")
    code = replace(code, "Ok(Step::Delegated(q))", """
        match select_binder(left,right,q.retained) {
            Some(work)=>Ok(Step::Binder(q,work)), None=>Ok(Step::Delegated(q)),
        }""")
    marker = """        }
    {
        let left=read_head(arena,q.terms.left);"""
    code = replace(code, marker, """        },
        is_binder_query(q) ==> (r matches Ok(Step::Binder(_, _))),
    {
        let left=read_head(arena,q.terms.left);""")
    # Tag the originating Rust shortcut without changing its test.
    shortcut = r"(if sort.is_strict\(\).*?\{\s*)Step::Complete\(true\)"
    if len(re.findall(shortcut, code, re.S)) != 1:
        raise ValueError("missing outer shortcut")
    code = re.sub(shortcut, r"\1Step::OriginalShortcut", code, flags=re.S)
    shortcut = r"(if arena.structurally_equal_dag\(left, right\) \{\s*)Step::Complete\(true\)"
    if len(re.findall(shortcut, code, re.S)) != 1:
        raise ValueError("missing reduced shortcut")
    code = re.sub(shortcut, r"\1Step::ReducedShortcut(Query{terms:Terms{left,right},..query})", code, flags=re.S)
    arm = "Ok(Step::Complete(true))=>direct_equality(context,query),"
    if code.count(arm) != 2:
        raise ValueError("expected compare_formed and public_frame")
    code = code.replace(arm, arm + """
        Ok(Step::OriginalShortcut)=>direct_equality(context,query),
        Ok(Step::ReducedShortcut(next))=>direct_equality(context,query) && forwarded(context,query,next)
            && meaning(next.terms.left)==meaning(next.terms.right),
        Ok(Step::Binder(next,w))=>public_binder(context,query,next,w),""")
    flag = "Ok(Step::Delegated(next))=>may_delegate(context,next)"
    if code.count(flag) != 2:
        raise ValueError("expected both non-binder recursive exits")
    code = code.replace(flag, flag + " && !is_binder_query(next)")
    return code.rstrip()[:-1] + "\n" + template + "\n}\n"


def check(verus, compiler, out):
    if "Version: " + VERUS not in (s.strip() for s in subprocess.check_output([verus, "--version"], text=True).splitlines()):
        raise ValueError("unexpected Verus version")
    src = read(compiler)
    out.mkdir(parents=True, exist_ok=True)
    equality = equality_source(out)
    verify_case(verus, out, "public_binder_entry", generated(src, equality))
    controls = [
        ("domain_pair", "terms(ld, rd)", "terms(rd, ld)"),
        ("bound_domain", "domain: ld,\n                        codomains: terms(lc, rc)",
         "domain: rd,\n                        codomains: terms(lc, rc)"),
        ("codomain_pair", "codomains: terms(lc, rc)", "codomains: terms(lc, lc)"),
        ("first_infer", "types.left,\n                Work::TypeSort", "types.right,\n                Work::TypeSort"),
        ("tail_policy", "                    retained,\n                },\n            )\n        }\n\n        fn motives",
         "                    retained: &expand_all,\n                },\n            )\n        }\n\n        fn motives"),
        ("forget_frame", "pending.push(Pending::Conversion(next));\n                                current = Operation::Infer(term);",
         "current = Operation::Infer(term);"),
        ("wrong_operation", "pending.push(Pending::Conversion(next));\n                                current = Operation::Infer(term);",
         "let term = match &next { comparison::Work::TypeSort { types, .. } => types.right, _ => term };\n"
         "                                pending.push(Pending::Conversion(next));\n                                current = Operation::Infer(term);"),
    ]
    for name, old, new in controls:
        changed = dict(src)
        changed["typing.rs"] = replace(src["typing.rs"], old, new)
        verify_case(verus, out, name, generated(changed, equality), "postcondition not satisfied")
    entry_controls = [
        ("original_right", "term: query.terms.right,\n                            expected: query.shared_type,",
         "term: query.terms.left,\n                            expected: query.shared_type,", "assertion failed"),
        ("normalized_right", "head(arena, context, query.terms.right, budget, query.retained)?;",
         "head(arena, context, query.terms.left, budget, query.retained)?;", "assertion failed"),
    ]
    for name, old, new, diagnostic in entry_controls:
        changed = dict(src)
        changed["typing.rs"] = replace(src["typing.rs"], old, new)
        verify_case(verus, out, name, generated(changed, equality), diagnostic)
    print(f"Public Pi/Sigma conversion entry passed Verus and {len(controls) + len(entry_controls)} source controls.", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", default="verus")
    p.add_argument("--compiler", type=Path, default=ROOT/".omega")
    p.add_argument("--out", type=Path, default=ROOT/".out/binder-entry")
    a = p.parse_args()
    check(a.verus, a.compiler, a.out)
