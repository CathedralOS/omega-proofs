"""Follow successful checks of closed kernel atoms through the certificate receiver."""

import argparse
import os
from pathlib import Path

import verify
from soundness.application.check import TYPING, arm, change, one
from soundness.key_binding.check import prepare
from soundness.receiver.example import run_example
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def projected(raw):
    model = (HERE / "checker.rs.in").read_text(encoding="utf-8")
    s = " ".join(raw.split())
    for required in (
        "judgments::check(arena, context, term, expected, budget)",
        "let inferred = infer_type(arena, context, term, budget)?; inferred_sort(arena, context, term, inferred, budget)",
        "drive(arena, context, Operation::Check { term, expected }, budget) .map(JudgmentValue::require_checked)",
        "node => infer_leaf_type(arena, &context, node)?",
        "let head = weak_head_normalize(arena, context.signature(), inferred, budget)?; match arena.get(head) { Term::Sort(sort) => Ok(sort)",
        "let shared_type = arena.insert(Term::Sort(expected_sort));",
        "if sort.is_strict() || arena.structurally_equal_dag(query.terms.left, query.terms.right)",
        "if arena.structurally_equal_dag(left, right) { Step::Complete(true)",
        "(Term::Sort(left), Term::Sort(right)) => Step::Complete(sorts_equal(&left, &right))",
        "(Term::Two, Term::Two) | (Term::TwoZero, Term::TwoZero) | (Term::TwoOne, Term::TwoOne) | (Term::Empty, Term::Empty) => Step::Complete(true)",
        "_ => Step::Complete(false)",
        "if !equal { return Err(CoreError::TypeMismatch { expected, actual }); } value = JudgmentValue::Checked;",
    ):
        if required not in s:
            raise ValueError("Review the closed-atom projection: " + required)
    cache = {"Type": "false", "Strict": "true"}
    for src, tag in (("Two", "BOOL_SORT"), ("Empty", "EMPTY_SORT")):
        k = one(
            s,
            rf"Term::{src} => Ok\(arena.insert\(Term::Sort\(Sort::(Type|Strict)\(Level::Constant\(0\)\)\)\)\)",
        )
        model = change(model, "@@" + tag + "@@", cache[k])
    k = one(s, r"Term::TwoZero \| Term::TwoOne => Ok\(arena.insert\(Term::(\w+)\)\)")
    model = change(model, "@@INHABITANT@@", k)
    k = one(
        s,
        r"sort.level\(\).successor\(\).ok_or\(CoreError::LevelOverflow\)\?; Ok\(arena.insert\(Term::Sort\(Sort::(Type|Strict)\(level\)\)\)\)",
    )
    model = change(model, "@@HIGHER_SORT@@", cache[k])
    a = arm(raw, r"Operation::Check \{ term, expected \}")
    b = arm(raw, r"Operation::CheckFormed \{\s*term,\s*expected,\s*sort,\s*\}")
    wait = arm(raw, r"Pending::CheckExpected \{ term, expected \}")
    if (
        "sort: Some(sort)" not in wait
        or "inferred_sort(arena, &context, expected, inferred, budget)?" not in wait
    ):
        raise ValueError("Review the sorts supplied to checking")
    for tag, body in (
        ("EXPECT_INPUT", a),
        ("TERM_INPUT", b[b.index("let shared_type =") :]),
    ):
        model = change(
            model, "@@" + tag + "@@", one(body, r"current = Operation::Infer\((\w+)\)")
        )
    query = arm(raw, r"Pending::CheckActual \{\s*expected,\s*shared_type,\s*\}")
    model = change(
        model, "@@COMPARISON@@", one(query, r"Query::ordinary\((\w+, \w+, \w+)\)")
    )
    return model


def program(compiler, raw):
    base = prepare(compiler)
    rules = (HERE / "rules.rs.in").read_text(encoding="utf-8")
    base = change(
        base,
        "uninterp spec fn is_type(sig: Seq<DeclView>, arity: u32, prefix: Seq<int>, ty: int) -> bool;",
        "",
    )
    base = change(
        base,
        "uninterp spec fn derives(sig: Seq<DeclView>, arity: u32, ctx: Seq<int>, term: int, ty: int) -> bool;",
        rules,
    )
    start = base.index("#[verifier::external_body]\nfn formation_infer_sort(")
    end = base.index("#[verifier::external_body]\nfn check_inductive_block(", start)
    base = (
        base[:start]
        + (HERE / "signature.rs.in").read_text(encoding="utf-8")
        + "\n"
        + base[end:]
    )
    base = change(
        base,
        "enum FormationError { InvalidInductiveDeclaration }",
        "enum FormationError { InvalidInductiveDeclaration, Ordinary }",
    )
    base = change(
        base,
        "Ok(s) => Ok(s), Err(failure) => Err(failure.error)",
        "Ok(s) => {assert(exists|w:Seq<nat>| forms(s.entries@,w)); Ok(s)}, Err(failure) => Err(failure.error)",
    )
    base = change(
        base,
        "let context = FormationContext::with_level_arity(declaration.level_arity)",
        """
                proof {
                    interprets_formation(prefix,widths);
                    assert(formed_signature(signature_meanings(prefix)));
                }
                let context = FormationContext::with_level_arity(declaration.level_arity)""",
    )
    marker = "#[verifier::external_body]\nfn drive_in_context("
    a = base.index(marker)
    end = base.index("{ unimplemented!() }", a)
    contract = base[a:end]
    inference = change(contract, "fn drive_in_context(", "fn drive_inference(")
    inference = change(
        inference, "requires formed_signature", "requires op is Infer,formed_signature"
    )
    driver = (
        contract.removeprefix("#[verifier::external_body]\n")
        + """{
        match op {
            Operation::Infer(t)=>drive_inference(_arena,c,Operation::Infer(t),_budget,cache),
            Operation::Check{term,expected}=>{
                check_type(_arena,c,term,expected,_budget)?;
                Ok(JudgmentValue::Checked)
            },
        }
    }"""
    )
    return (
        base[:a]
        + (HERE / "formation.rs.in").read_text(encoding="utf-8")
        + "\n"
        + projected(raw)
        + "\n"
        + inference
        + "{ unimplemented!() }\n"
        + driver
        + base[end + len("{ unimplemented!() }") :]
        + "\n"
        + (HERE / "received.rs.in").read_text(encoding="utf-8")
    )


def check(verus, compiler, out):
    raw = (compiler / TYPING).read_text(encoding="utf-8")
    base = program(compiler, raw)
    verify_case(verus, out, "received_ground", base)
    controls = [
        (
            "admit_boolean_value_as_type",
            "if !matches!(inferred,Atom::Universe(_,_))",
            "if false",
            "assert(atom_type(x))",
        ),
        (
            "discard_declaration_body",
            "match check_type(a,&checking_context(c),t,ty,b)",
            "match check_type(a,&checking_context(c),ty,ty,b)",
            "has_type(c.sig.entries@,c.arity,t,ty)",
        ),
        (
            "empty_in_wrong_universe",
            "Atom::Empty=>Ok(Atom::Universe(true,0))",
            "Atom::Empty=>Ok(Atom::Universe(false,0))",
            "proves_atom(x,a)",
        ),
        (
            "replace_witness_with_zero",
            "let inferred=infer_atom(term)?;",
            "let inferred=infer_atom(Atom::TwoZero)?;",
            "assert(proves_atom(term,expected))",
        ),
        (
            "compare_with_self",
            "compare_atoms(inferred, expected, shared_type)?",
            "compare_atoms(inferred, inferred, shared_type)?",
            "assert(proves_atom(term,expected))",
        ),
        ("forget_sort_kind", "k==j && l==r", "l==r", "left==right"),
        (
            "assume_ground_typing",
            "let shared_type=infer_atom(expected)?;",
            "if t==ty {return other_check(c,t,ty);} let shared_type=infer_atom(expected)?;",
            "precondition not satisfied",
        ),
    ]
    for name, original, replacement, diagnostic in controls:
        verify_case(verus, out, name, change(base, original, replacement), diagnostic)
    result = run_example(compiler, out, "ground_atoms")
    if not {
        "Reusing the Boolean type handle saved one inferred row and preserved the refusal",
        "256 matching keys, 256 retargeted refusals, 8 accepted valid judgments",
        "4 ordinary declarations checked with the same final theorem",
    } <= set(result.splitlines()):
        raise RuntimeError(result)
    (out / "compiled-ground.log").write_text(result, encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default=os.environ.get("VERUS", "verus"))
    parser.add_argument("--out", type=Path, default=verify.ROOT / ".out" / "ground")
    args = parser.parse_args()
    check(args.verus, verify.COMPILER, args.out)
