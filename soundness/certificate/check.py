from pathlib import Path

from soundness.closure.check_rust import read_sources
from soundness.formation_levels.check import source as formation_sources
from soundness.inference_cache.check import certificate_driver, driver_body
from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def annotated(compiler):
    rust = read_sources(compiler)["certificate.rs"]
    body = unique_match(
        rust,
        r"^pub fn verify_mathematical_certificate\(\s*arena: &mut TermArena,\s*certificate: &MathematicalCertificate,\s*budget: &mut Budget,\s*\) -> Result<\(\), CoreError> (\{.*?^\})",
    )
    _, typing = formation_sources(compiler)
    unique_match(
        typing,
        r"^    pub\(crate\) fn check_certificate_context\(\s*arena: &mut TermArena,\s*mut context: Context,\s*bindings: &\[TermHandle\],\s*term: TermHandle,\s*expected: TermHandle,\s*budget: &mut Budget,\s*\) -> Result<\(\), CoreError> \{",
    )
    certificate_driver(typing)
    driver = driver_body(typing, "check_certificate_context")
    driver = replace_once(
        driver,
        "for &binding in bindings {",
        """let ghost sig = context.sig@;
        let ghost arity = context.level_arity;
        proof { assert(context.bindings@ =~= Seq::<Handle>::empty());
            assert(meanings(bindings@.take(0)) =~= Seq::<int>::empty()); }
        for &binding in iter: bindings
        invariant
            context.sig@ == sig, context.level_arity == arity, formed_signature(sig),
            context.bindings@ == bindings@.take(iter.index()),
            formed_context(sig,arity,meanings(context.bindings@)),
            inferred.sig@ == sig, inferred.arity == arity, inferred.prefix@ == Seq::<Handle>::empty(),
        {
            let ghost previous = context.bindings@;""",
    )
    driver = replace_once(
        driver,
        "context.bindings.push(binding);",
        """proof {
            extend_formed(sig, arity, meanings(previous), meaning(binding));
            assert(meanings(previous.push(binding)) =~= meanings(previous).push(meaning(binding)));
            assert(previous.push(binding) =~= bindings@.take(iter.index() + 1));
        }
        context.bindings.push(binding);""",
    )
    driver = replace_once(
        driver,
        "        drive_in_context(\n            arena,\n            &context,\n            Operation::Check",
        """        proof { assert(context.bindings@ =~= bindings@); }
        drive_in_context(
            arena,
            &context,
            Operation::Check""",
    )
    template = (HERE / "entry.rs.in").read_text(encoding="utf-8")
    return replace_once(replace_once(template, "@@DRIVER@@", driver), "@@BODY@@", body)


def check(verus, compiler, out):
    source = annotated(compiler)
    verify_case(verus, out, "single", source)
    no_formation = replace_once(
        source, "inferred_sort(arena, &context, binding, ty, budget)?;", ""
    )
    verify_case(
        verus, out, "unchecked_context", no_formation, "precondition not satisfied"
    )
    wrong_goal = replace_once(
        source,
        "certificate.expected,\n        budget,",
        "certificate.term,\n        budget,",
    )
    verify_case(verus, out, "wrong_goal", wrong_goal, "postcondition not satisfied")
    wrong_binding = replace_once(
        source, "Operation::Infer(binding),", "Operation::Infer(expected),"
    )
    verify_case(
        verus, out, "wrong_binding", wrong_binding, "precondition not satisfied"
    )
    swapped = replace_once(
        source,
        "Operation::Check { term, expected },",
        "Operation::Check { term: expected, expected: term },",
    )
    verify_case(
        verus, out, "swapped_final_judgment", swapped, "postcondition not satisfied"
    )
