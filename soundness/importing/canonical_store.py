"""Relate in-place certificate rebuilding to stored finite syntax trees."""

from pathlib import Path

from soundness.arena_tree.check import model
from soundness.arena.row_summaries import fragment as row_summaries
from soundness.importing.canonical import canonical_code
from soundness.importing.canonical_key import row_equality
from soundness.levels.check_rust import replace_once
from soundness.reduction.check_focus import term_layout
from soundness.reduction.check_rebuild import rebuild_body
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def store_program(compiler, source):
    # The certificate projection checks the changed branch, its child slice,
    # and which term it inserts when the syntax table has no entry.
    canonical_code(source)
    _, layout = term_layout(compiler)
    body = rebuild_body(compiler, layout)
    # Changing a child requires a nonempty child slice; leaves cannot reach this call.
    body = replace_once(body, "=> self.clone(),", "=> unreachable!(),")
    template = (HERE / "canonical_store.rs.in").read_text(encoding="utf-8")
    return "\n".join(
        [
            model(compiler),
            row_summaries(compiler),
            replace_once(template, "@@BODY@@", body),
            row_equality(compiler, layout),
            (HERE / "canonical_table.rs.in").read_text(encoding="utf-8"),
        ]
    )


def check_store(verus, compiler, source, out):
    program = store_program(compiler, source)
    verify_case(verus, out, "store_rebuilt", program)

    for name, before, after, diagnostic in (
        (
            "allocate_past_checked_limit",
            "if !can_insert(&self.terms) {return Err(());}",
            "",
            "precondition not satisfied",
        ),
        (
            "cache_original",
            "table.insert(key,h);",
            "table.insert(key,original);",
            "postcondition not satisfied",
        ),
        (
            "return_original_on_hit",
            "return Ok(stored);",
            "return Ok(original);",
            "postcondition not satisfied",
        ),
        (
            "reuse_changed_row",
            "changed |= !children[i].same_handle",
            "changed |= false && !children[i].same_handle",
            "invariant not satisfied",
        ),
        (
            "swapped_pair",
            'first: *next.next().expect("one child per term slot"),\n                        second:',
            'second: *next.next().expect("one child per term slot"),\n                        first:',
            "postcondition not satisfied",
        ),
        (
            "wrong_replacement_tree",
            "witness(a,children[i]).0==witness(a,edges(r)[i].0).0",
            "witness(a,children[i]).0==witness(a,children[i]).0",
            "assertion failed",
        ),
        (
            "drop_generation",
            "self.arena_index == other.arena_index && self.generation == other.generation",
            "self.arena_index == other.arena_index",
            "postcondition not satisfied",
        ),
        (
            "omit_maximum_right",
            "pending.push((lr, rr));",
            "pending.push((lr, lr));",
            "loop invariant not satisfied",
        ),
        (
            "repeat_universe_argument",
            "a[i].same_level(&b[i])",
            "a[i].same_level(&b[0])",
            "invariant not satisfied",
        ),
        (
            "skip_constant_levels",
            "same_levels(__self_1,__arg1_1)",
            "true",
            "postcondition not satisfied",
        ),
    ):
        verify_case(verus, out, name, replace_once(program, before, after), diagnostic)
    return program
