"""Connect Omega's public shifted comparison to the concrete arena and lift."""

from hashlib import sha256
from pathlib import Path

from soundness.application.check import change, one
from soundness.ground.product_frames import exact
from soundness.receiver.example import run_example
from soundness.reduction.check_focus import KERNEL, term_layout
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def module(compiler, mutation=None):
    source = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    exact(source, "self.structurally_equal_shifted(left,right,0)")
    loop = one(source, r"pub fn structurally_equal_shifted\((.*?^    \})")
    payload = one(
        source, r"fn payloads_equal\(&self, other: &Term\) -> bool (\{.*?^        \})"
    )
    if (
        sha256(loop.encode()).hexdigest()
        != "fdc7db604b6f4f6ca5645cd0dc28a30c83e522da45214584b5e42b101ae50eb0"
    ):
        raise ValueError("Review the public shifted comparison")
    if (
        sha256(payload.encode()).hexdigest()
        != "23f69b599cc1221b07f907fcde691d362b574b3d0204dcba6e073e02d4e1a17f"
    ):
        raise ValueError("Review the term payload comparator")
    inductive = (compiler / KERNEL / "inductive.rs").read_text(encoding="utf8")
    if mutation:
        if mutation[0] in loop:
            loop = change(loop, *mutation)
        else:
            inductive = change(inductive, *mutation)
    member = one(
        inductive,
        r"for m in 0\.\.nm \{\s*(let rec_pos = position \+ nm \+ nc \+ m;.*?)\n    \}",
    )
    exact(member, "let rec_pos=position+nm+nc+m;let rec_decl=&declarations[rec_pos];")
    exact(
        member,
        "if rec_decl.kind!=(DeclarationKind::Recursor{inductive:base+m as u32,})||rec_decl.body.is_some()||rec_decl.level_arity!=level_arity+1{return Err(SignatureCheckError{declaration:rec_pos,error:CoreError::InvalidInductiveDeclaration,});}",
    )
    exact(
        member,
        "let expected_rec_ty=build_recursor_type(arena,base,m,level_arity,&param_types,&all_index_types,&parsed_ctors,);",
    )
    compared = one(
        member,
        r"if !arena.structurally_equal\(rec_decl.ty, (expected_rec_ty|rec_decl.ty)\) \{\s*return Err\(SignatureCheckError \{\s*declaration: rec_pos,\s*error: CoreError::InvalidRecursorType,",
    )
    removal = one(loop, r"active\.remove\(&\(pair\.(0, pair\.1|1, pair\.0)\)\);")
    right = one(
        loop,
        r"left\.subterms\(\)\.iter\(\)\.zip\(right\.subterms\(\)\.iter\(\)(\.rev\(\)|)\)\.rev\(\)",
    )
    boundary, increment = one(
        loop,
        r"if \*left (>=|>) pair\.2 => \{\s*left\.checked_add\((inserted_binders|0)\)",
    )
    child_increment = one(
        loop, r"let Some\(depth\) = pair\.2\.checked_add\((binders|0)\)"
    )
    cache = one(loop, r"if complete\.contains\(&(\w+|\(pair\.0, pair\.1, 0\))\)")

    _, layout = term_layout(compiler)
    payload = change(payload, "match (self, other)", "match (l,r)")
    payload = change(
        payload,
        "$((Term::$variant { .. }, Term::$variant { .. }) => true,)+",
        "\n".join(f"(Term::{k}{{..}},Term::{k}{{..}})=>true," for k in layout),
    )
    payload = change(
        payload,
        "(Term::Sort(left), Term::Sort(right)) => left == right",
        "(Term::Sort(left), Term::Sort(right)) => left.same_sort(right)",
    )
    payload = change(
        payload,
        "left == right && left_levels == right_levels",
        "left == right && same_levels(left_levels,right_levels)",
    )
    header = "fn same_payload(l:&Term,r:&Term)->(yes:bool) ensures yes==(label(l)==label(r) && !(l is Dummy))\n"
    state = (HERE / "shifted_state.rs.in").read_text(encoding="utf8")
    code = (HERE / "shifted_loop.rs.in").read_text(encoding="utf8")
    for key, expression in (
        ("BOUNDARY", boundary),
        ("AMOUNT", "amount" if increment == "inserted_binders" else "0"),
        ("BINDERS", "b" if child_increment == "binders" else "0"),
        ("CACHE_KEY", "done_key" if cache == "pair" else "open_key"),
        ("RIGHT_SLOT", "rs.len()-1-i" if right else "i"),
        ("REMOVE", "open_key" if removal.startswith("0") else "key((pair.1,pair.0,0))"),
    ):
        code = change(code, "@@" + key + "@@", expression)
    guard = (HERE / "recursor_guard.rs.in").read_text(encoding="utf8")
    guard = change(
        guard,
        "@@EXPECTED@@",
        "expected_rec_ty" if compared == "expected_rec_ty" else "supplied",
    )
    return (
        "\nmod shifted_equality {use super::*;verus! {\n"
        + header
        + payload
        + "\n"
        + state
        + code
        + guard
        + "\n}}\n"
    )


def controls(verus, compiler, program, out):
    good = module(compiler)
    for name, before, after, function, error in (
        (
            "skip_first_free",
            "if *left >= pair.2",
            "if *left > pair.2",
            "compare_payload",
            "postcondition not satisfied",
        ),
        (
            "ignore_shift",
            "left.checked_add(inserted_binders)",
            "left.checked_add(0)",
            "compare_payload",
            "postcondition not satisfied",
        ),
        (
            "discard_completed_depth",
            "complete.contains(&pair)",
            "complete.contains(&(pair.0, pair.1, 0))",
            "structurally_equal_shifted",
            "invariant not satisfied",
        ),
        (
            "lose_binder",
            "pair.2.checked_add(binders)",
            "pair.2.checked_add(0)",
            "structurally_equal_shifted",
            "assert(child==children(",
        ),
        (
            "reverse_right_children",
            "zip(right.subterms().iter())",
            "zip(right.subterms().iter().rev())",
            "structurally_equal_shifted",
            "assert(child==children(",
        ),
        (
            "remove_reversed_active_pair",
            "active.remove(&(pair.0, pair.1))",
            "active.remove(&(pair.1, pair.0))",
            "structurally_equal_shifted",
            "invariant not satisfied",
        ),
        (
            "compare_supplied_recursor_to_itself",
            "structurally_equal(rec_decl.ty, expected_rec_ty)",
            "structurally_equal(rec_decl.ty, rec_decl.ty)",
            "matches_built",
            "postcondition not satisfied",
        ),
    ):
        mutant = change(program, good, module(compiler, (before, after)))
        verify_case(
            verus,
            out,
            name,
            mutant,
            error,
            module="shifted_equality",
            function=function,
        )


def compiled(compiler, out):
    result = run_example(compiler, out, "shifted_equality")
    if (
        "Shifted structural equality: 8 public comparisons matched."
        not in result.splitlines()
    ):
        raise ValueError(result)
    (out / "compiled.log").write_text(result, encoding="utf8")
