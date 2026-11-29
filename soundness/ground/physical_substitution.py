"""Run top-binder substitution on the certificate's concrete, generation-checked arena."""

from pathlib import Path

from soundness.application.check import change, one
from soundness.ground.declarations import KERNEL
from soundness.ground.driver import matching
from soundness.ground.product_frames import exact
from soundness.remapping.check import annotated
from soundness.verus_run import verify_case

HERE = Path(__file__).parent


def module(compiler, mutation=None):
    # The existing independent worklist extraction checks the pinned blob and
    # reads the exact cached index, binder arithmetic, pop order and change test.
    projected = annotated(compiler, mutation)
    source = (compiler / KERNEL / "substitution.rs").read_text(encoding="utf8")
    if mutation:
        source = change(source, *mutation)
    body = (HERE / "remap_loop.rs.in").read_text(encoding="utf8")
    exact(source, "if amount==0{return term;}")
    exact(
        source,
        "Self::Shift{..}|Self::Substitute{..}=>arena.required_bindings(term).is_some_and(|required|required<=scope),",
    )
    exact(
        source,
        'Self::Shift{..}|Self::Substitute{..}=>scope.checked_add(binders).expect("term binder depth overflow"),',
    )
    exact(
        source,
        "Work::Enter{term,scope}=>{if let Some(&result)=mapped.get(&(term,"
        + ("0" if "mapped.get(&(term, 0))" in projected else "scope")
        + ")){values.push(result);continue;}",
    )
    exact(source, "remap(arena,term,cutoff,Remapping::Shift{amount})")
    exact(source, "remap(arena,body,0,Remapping::Substitute{argument})")
    comparison, increment = one(
        source,
        r"\(Self::Shift \{ amount \}, Term::Variable\(index\)\) if \*index (>=|>) scope => \{\s*"
        r'let index = index\.checked_add\((amount|0)\)\.expect\("variable shift overflow"\);\s*'
        r"Ok\(arena\.insert\(Term::Variable\(index\)\)\)\s*\}",
    )
    cutoff, amount = one(
        source,
        r"std::cmp::Ordering::Equal => Ok\(shift\(arena, argument, (0|scope), (scope|0)\)\),",
    )
    exact(source, "let index=index-1;Ok(arena.insert(Term::Variable(index)))")
    exact(
        source,
        "let result=if changed{let rebuilt=node.with_children(&children[..slots.len()]);arena.insert(rebuilt)}else{term};",
    )
    exact(
        source,
        "pending.extend(slots.iter().rev().map(|(term,binders)|Work::Enter{term,scope:operation.child_scope(scope,"
        + ("0" if "child_scope(scope, 0)" in projected else "binders")
        + "),}));",
    )
    if "mapped.get(&(term, 0))" in projected:
        body = change(body, "mapped.get(&encoded)", "mapped.get(&key(term,0))")
    if "child_scope(scope, 0)" in projected:
        body = change(
            body,
            "let d=scope.checked_add(b).ok_or(())?;",
            "let d=scope.checked_add(0).ok_or(())?;",
        )
    if "children[0] = values.pop()" in projected:
        body = change(
            body,
            "n-=1;children[n]=results.pop().unwrap().h;",
            "n-=1;children[0]=results.pop().unwrap().h;",
        )
    if "changed = false;" in projected:
        body = change(
            body, "changed=!slots[i].0.same_handle(&kids[i]);", "changed=false;"
        )

    def template(name):
        return (HERE / name).read_text(encoding="utf8")

    leaf = template("remap_storage.rs.in")
    for name, value in (
        ("CUTOFF", cutoff),
        ("AMOUNT", amount),
        ("COMPARISON", comparison),
        ("INCREMENT", increment),
    ):
        leaf = change(leaf, "@@" + name + "@@", value)
    return (
        "\nverus! {\n"
        + template("structural_substitution.rs.in")
        + "\n}\nmod physical_remap {use super::*;verus! {\n"
        + template("remap_state.rs.in")
        + leaf
        + body
        + "\n}}\nverus! {\n"
        + template("remap_telescopes.rs.in")
        + "\n}\n"
    )


def attach(program, compiler):
    start = program.index("mod application_driver {")
    end = matching(program, program.index("{", start))
    app = program[start:end]
    first = app.index("fn substitute_fiber(")
    last = app.index("fn infer_leaf(", first)
    app = (
        app[:first]
        + (HERE / "applied_remap.rs.in").read_text(encoding="utf8")
        + app[last:]
    )
    return program[:start] + app + program[end:] + module(compiler)


def controls(verus, compiler, program, out):
    good = module(compiler)
    for name, before, after, msg in (
        (
            "share_at_wrong_depth",
            "mapped.get(&(term, scope))",
            "mapped.get(&(term, 0))",
            "unique_key(term,scope,hit.term@,hit.scope@)",
        ),
        (
            "lose_edge_binders",
            "scope: operation.child_scope(scope, binders)",
            "scope: operation.child_scope(scope, 0)",
            "pre.push(wanted(&start,child,d as nat,arg))",
        ),
        (
            "reverse_child_pop",
            "children[index] = values.pop()",
            "children[0] = values.pop()",
            "children@[j]==v[cut+j].h",
        ),
        (
            "reuse_changed_parent",
            "|((child, _), new)| child != new",
            "|((child, _), new)| false",
            "slots@[j].0==kids@[j]",
        ),
    ):
        verdict = change(program, good, module(compiler, (before, after)))
        verify_case(
            verus, out, name, verdict, msg, module="physical_remap", function="walk"
        )
    for name, before, after, diagnostic in (
        (
            "capture_the_open_replacement",
            "shift(arena, argument, 0, scope)",
            "shift(arena, argument, 0, 0)",
            "assert(view(&s.terms,id)==wanted",
        ),
        (
            "borrow_the_outer_cutoff",
            "shift(arena, argument, 0, scope)",
            "shift(arena, argument, scope, scope)",
            "assert(view(&s.terms,id)==wanted",
        ),
        (
            "skip_the_first_free_variable",
            "if *index >= scope",
            "if *index > scope",
            "postcondition not satisfied",
        ),
        (
            "forget_the_shift_amount",
            "index.checked_add(amount)",
            "index.checked_add(0)",
            "assert(view(&s.terms,id)==wanted",
        ),
    ):
        verdict = change(program, good, module(compiler, (before, after)))
        verify_case(
            verus,
            out,
            name,
            verdict,
            diagnostic,
            module="physical_remap",
            function="leaf",
        )
    before = "required=previous.max(child_bound.saturating_sub(binders));"
    verify_case(
        verus,
        out,
        "mark_compounds_closed",
        change(program, before, "required=0;"),
        "s.1 as int<=required as int+b",
        function="TermArena::row_bound",
    )
