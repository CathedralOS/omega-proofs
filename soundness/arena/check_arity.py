"""Check the universe-parameter summary computed before storing a term."""

from pathlib import Path

from soundness.binders.check_level import annotated
from soundness.levels.check_rust import replace_once, reviewed_source, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def arity_function(compiler):
    source = reviewed_source(compiler)
    body = unique_match(
        source, r"pub fn parameter_arity\(&self\) -> u32 (\{.*?^        \})"
    )
    body = replace_once(
        body,
        "while let Some(level) = pending.pop() {",
        """loop
                invariant
                    scoped(self,bound) == (arity<=bound && stack_scoped(pending@,bound)),
                decreases stack_size(pending@),
            {
                let ghost old = pending@;
                let Some(level) = pending.pop() else {
                    assert(old.len()==0);
                    break;
                };
                assert(old==pending@.push(level));
                assert(old.last()==level && old.drop_last()==pending@);
                assert(stack_scoped(old,bound)==(scoped(level,bound) && stack_scoped(pending@,bound)));
                assert(stack_size(old)==size(level)+stack_size(pending@));""",
    )
    body = replace_once(
        body,
        "let mut arity = 0;",
        """let mut arity = 0;
        proof {
            assert(pending@.drop_last().len()==0 && pending@.last()==self);
            reveal_with_fuel(stack_scoped,2);
        }""",
    )
    body = replace_once(
        body,
        "Level::Successor(inner) => pending.push(inner),",
        """Level::Successor(inner) => {
            proof { pushed_level(pending@,inner,bound); }
            pending.push(inner);
        },""",
    )
    body = replace_once(
        body,
        "pending.push(left);",
        "proof { pushed_level(pending@,left,bound); }\n                        pending.push(left);",
    )
    body = replace_once(
        body,
        "pending.push(right);",
        """proof { pushed_level(pending@,right,bound); }
        pending.push(right);
        proof {
            assert(pending@.drop_last().drop_last()==old.drop_last());
            reveal_with_fuel(stack_scoped,3);
            reveal_with_fuel(stack_size,3);
        }""",
    )
    # The instrumented bound is arbitrary except at the saturation point.
    function = (
        """verus! {
        proof fn pushed_level<'a>(xs:Seq<&'a Level>,l:&'a Level,b:u32)
            ensures stack_scoped(xs.push(l),b)==(scoped(l,b)&&stack_scoped(xs,b)),
                stack_size(xs.push(l))==size(l)+stack_size(xs),
        { assert(xs.push(l).drop_last() =~= xs); }
        impl Level {
        #[verifier::loop_isolation(false)]
        fn parameter_arity(&self,Ghost(bound):Ghost<u32>)->(r:u32)
            requires bound < u32::MAX,
            ensures (r<=bound)==scoped(self,bound),
    """
        + body
        + "\n} }\n"
    )
    return function


def check(verus, compiler, out):
    code = annotated(compiler) + "\n" + arity_function(compiler)
    verify_case(verus, out, "arity", code)
    verify_case(
        verus,
        out,
        "off_by_one_arity",
        replace_once(code, "arity.max(index.saturating_add(1))", "arity.max(*index)"),
        "invariant not satisfied",
    )
    verify_case(
        verus,
        out,
        "discard_arity_branch",
        replace_once(code, "pending.push(left);", "pending.push(right);"),
        "invariant not satisfied",
    )
