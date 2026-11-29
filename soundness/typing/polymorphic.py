"""Specialize the shared physical remap worklist for universe arguments."""

from pathlib import Path

from soundness.application.check import change, one
from soundness.binders.check_level import annotated as scope_checker
from soundness.ground.declarations import KERNEL
from soundness.ground.physical_substitution import module as physical_worklist
from soundness.ground.product_frames import exact
from soundness.verus_run import verify_case

HERE = Path(__file__).parent


def caller_operand(typing):
    argument = one(
        typing,
        r"for level in &levels \{\s*check_level\((context\.level_arity\(\)|declaration\.level_arity), level\)\?;",
    )
    return "arity" if argument == "context.level_arity()" else "row.level_arity"


def argument_code(term):
    lookup = one(
        term,
        r"arguments\s*\.get\(usize::try_from\((index|0)\)\.unwrap_or\(usize::MAX\)\)\s*\.cloned\(\)\s*\.ok_or\(index\)",
    )
    template = (HERE / "level_arguments.rs.in").read_text(encoding="utf8")
    return change(template, "@@LOOKUP@@", "i" if lookup == "index" else "0u32")


def tree_code(source):
    flag = one(
        source,
        r"Self::Levels \{ \.\. \} => arena\.has_level_params\(term\) == Some\((true|false)\)",
    )
    template = (HERE / "level_trees.rs.in").read_text(encoding="utf8")
    return change(template, "@@SKIP_FLAG@@", flag)


def module(compiler):
    source = (compiler / KERNEL / "substitution.rs").read_text(encoding="utf8")
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    exact(
        typing,
        "for level in &levels { check_level(context.level_arity(), level)?; } instantiate_levels(arena, declaration.ty, &levels)",
    )
    exact(source, "Self::Levels { .. } | Self::Constants { .. } => 0,")
    exact(
        source,
        "let level=instantiate_level(&old_level,arguments)?; let sort=match sort {Sort::Type(_)=>Sort::Type(level),Sort::Strict(_)=>Sort::Strict(level),}; Ok(arena.insert(Term::Sort(sort)))",
    )
    exact(
        source,
        "let declaration=*declaration; let levels=levels.iter().map(|level|instantiate_level(level,arguments)).collect::<Result<Vec<_>,_>>()?; Ok(arena.insert(Term::Constant{declaration,levels,}))",
    )
    shared = physical_worklist(compiler)
    state = shared.split("mod physical_remap {use super::*;verus! {", 1)[1]
    state = state[: state.index("#[derive(Copy,Clone)]\npub(super) enum Operation")]
    common = shared[
        shared.index("spec fn parts(") : shared.index("proof fn constructor(")
    ]
    finish = shared[
        shared.index("fn finish(s:&mut TermArena,start:") : shared.index(
            "#[verifier::exec_allows_no_decreases_clause]",
            shared.index("fn finish(s:&mut TermArena,start:"),
        )
    ]
    walk = shared[
        shared.index("fn walk(s:&mut TermArena") : shared.index(
            "pub(super) fn shift(s:&mut TermArena"
        )
    ]
    walk = walk.replace("op:Operation", "op:&[Level]")
    walk = change(
        walk,
        "(old(s).entry(root) matches Some(v) && v.1<=scope)",
        "(old(s).entry(root) matches Some(v) && !v.2)",
    )
    walk = change(walk, "let d=scope.checked_add(b).ok_or(())?;", "let d=0u32;")
    scope = scope_checker(compiler)
    scope = scope[scope.index("fn check_level(") : scope.rindex("}")]
    return (
        "\nmod physical_universes {use super::*;use super::physical_remap::insert;verus! {\n"
        + "".join(
            [
                "enum CoreError { UnboundLevelParameter{index:u32,arity:u32} }\n",
                scope,
                state,
                tree_code(source),
                common,
                (HERE / "level_term_leaf.rs.in").read_text(encoding="utf8"),
                finish,
                "#[verifier::loop_isolation(false)]\n#[verifier::rlimit(50)]\n#[verifier::exec_allows_no_decreases_clause]\n",
                walk,
                (HERE / "level_scope_result.rs.in").read_text(encoding="utf8"),
                (HERE / "instance_scope.rs.in").read_text(encoding="utf8"),
            ]
        )
        + "\n}}\n"
    )


def attach(program, compiler):
    levels = argument_code((compiler / KERNEL / "term.rs").read_text(encoding="utf8"))
    return change(
        program, "impl Clone for Level {", levels + "\nimpl Clone for Level {"
    ) + module(compiler)


def controls(verus, compiler, program, out):
    from soundness.typing.physical import leaf_code, operands

    typing, term = [
        (compiler / KERNEL / f).read_text(encoding="utf8")
        for f in ("typing.rs", "term.rs")
    ]
    source = (compiler / KERNEL / "substitution.rs").read_text(encoding="utf8")
    changed = change(
        source,
        "arena.has_level_params(term) == Some(false)",
        "arena.has_level_params(term) == Some(true)",
    )
    verify_case(
        verus,
        out,
        "skip_parameterized_type",
        change(program, tree_code(source), tree_code(changed)),
        "r==(s.entry(h)",
        module="physical_universes",
        function="permits_skip",
    )
    changed = change(
        term,
        ".get(usize::try_from(index).unwrap_or(usize::MAX))",
        ".get(usize::try_from(0).unwrap_or(usize::MAX))",
    )
    verify_case(
        verus,
        out,
        "always_first_universe",
        change(program, argument_code(term), argument_code(changed)),
        "r==arguments_at(args@)(i)",
        module="cloned_universes",
        function="apply",
    )
    changed = change(
        typing,
        "check_level(context.level_arity(), level)?;",
        "check_level(declaration.level_arity, level)?;",
    )
    values = operands(typing, term)
    verify_case(
        verus,
        out,
        "use_declaration_scope",
        change(
            program,
            leaf_code(values, caller_operand(typing)),
            leaf_code(values, caller_operand(changed)),
        ),
        "synthesis(",
        module="physical_leaves",
        function="infer",
    )
