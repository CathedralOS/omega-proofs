"""Instantiate the checked context driver with concrete mutable arena snapshots."""

from pathlib import Path

from soundness.importing.check import composed_entry
from soundness.levels.check_rust import replace_once

HERE = Path(__file__).resolve().parent


def driver(compiler):
    frame = composed_entry(compiler, "")

    def section(first, last):
        return frame[frame.index(first) : frame.index(last, frame.index(first))]

    types = section("spec fn formed_context", "#[verifier::external_body]")
    types = replace_once(types, "struct TermArena { initial:u64 }", "")
    types += section("impl Context {", "#[verifier::external_body]")
    extend = section("proof fn extend_formed", "mod typing")
    extend = replace_once(extend, "next: int", "next: Option<Tree>")
    context = section("mod typing", "fn verify_mathematical_certificate(")
    context = replace_once(
        context,
        "    pub(super) fn check_certificate_context(",
        "    #[verifier::loop_isolation(false)]\n    pub(super) fn check_certificate_context(",
    )
    context = replace_once(
        context,
        "        ensures result.is_ok()",
        """            allocation_ready(&old(arena).terms),good(&old(arena).terms,bindings@),known(&old(arena).terms,physical(term)),known(&old(arena).terms,physical(expected)),
        ensures result.is_ok()""",
    )
    context = replace_once(
        context,
        "        let mut inferred =",
        "        let ghost start=arena.terms;\n        let mut inferred =",
    )
    context = replace_once(
        context,
        "            context.sig@ == sig,",
        "            arena.terms.keeps(&start),allocation_ready(&arena.terms),\n            context.sig@ == sig,",
    )
    context = replace_once(
        context,
        "            let ty = drive_in_context(",
        """            let ghost pre=arena.terms;
            proof {keep_values(&start,&pre,previous);old_witness(&start,&pre,physical(binding));}
            let ty = drive_in_context(""",
    )
    context = replace_once(
        context,
        "            inferred_sort(arena,",
        """            let ghost mid=arena.terms;
            proof {keeps_transitive(&start,&pre,&mid);keep_values(&start,&mid,previous);old_witness(&start,&mid,physical(binding));}
            inferred_sort(arena,""",
    )
    context = replace_once(
        context,
        "            extend_formed(sig,",
        "            keeps_transitive(&start,&mid,&arena.terms);\n            extend_formed(sig,",
    )
    context = replace_once(
        context,
        "proof { assert(context.bindings@ =~= bindings@); }",
        "proof { assert(context.bindings@ =~= bindings@);restore_inputs(&start,&arena.terms,bindings@,term,expected); }",
    )
    context = replace_once(
        context,
        "        ensures result.is_ok() ==> {",
        "        ensures result.is_ok() ==> {\n            &&& final(arena).terms.keeps(&old(arena).terms)",
    )
    context = replace_once(
        context,
        "        drive_in_context(\n            arena,",
        "        let ghost previous=arena.terms;\n        let result=drive_in_context(\n            arena,",
    )
    context = replace_once(
        context,
        ".map(JudgmentValue::require_checked)",
        ".map(JudgmentValue::require_checked);\n        proof {keeps_transitive(&start,&previous,&arena.terms);}\n        result",
    )
    pre, body = context.split("        let ghost start=arena.terms;", 1)
    context = (
        pre.replace("meanings(", "values(&old(arena).terms,").replace(
            "meaning(", "tree_at(&old(arena).terms,"
        )
        + "        let ghost start=arena.terms;"
        + body.replace("meanings(", "values(&start,").replace(
            "meaning(", "tree_at(&start,"
        )
    )
    entry = frame[frame.index("    // Keep shared syntax") :].removesuffix("}\n}\n")
    entry = replace_once(
        entry,
        "let certificate = share(arena.initial, certificate)?;",
        """let ghost start=arena.terms;
    let ghost input=*certificate;
    let certificate = concrete_certificate(arena,certificate,summaries)?;
    let ghost shared=arena.terms;
    proof {checked_inputs(&start,&input,&shared,&certificate);}""",
    )
    entry = replace_once(
        entry,
        "    crate::typing::check_certificate_context(",
        """    proof {
        restore_inputs(&shared,&arena.terms,certificate.context@,certificate.term,certificate.expected);
        assert(signatures(&shared,certificate.signature@)==view(&certificate,|h:H|tree_at(&shared,h)).signature);
    }
    crate::typing::check_certificate_context(""",
    )
    entry = replace_once(
        entry,
        "    crate::typing::check_certificate_context(",
        "    let ghost typed=arena.terms;\n    let result=crate::typing::check_certificate_context(",
    )
    entry = (
        entry.rstrip()
        + ";\n    proof {if result.is_ok() {keeps_transitive(&start,&shared,&typed);keeps_transitive(&start,&typed,&arena.terms);}}\n    result"
    )
    code = (HERE / "concrete_driver.rs.in").read_text(encoding="utf-8")
    for key, value in (
        ("FRAME_TYPES", types),
        ("EXTEND", extend),
        ("CONTEXT", context),
        ("ENTRY", entry),
    ):
        code = replace_once(
            code,
            "@@" + key + "@@",
            value.replace("Seq::<int>", "Seq::<Option<Tree>>")
            .replace("Seq<int>", "Seq<Option<Tree>>")
            .replace("Handle", "H"),
        )
    return code
