"""Connect concrete import and mutable kernel checking to the caller's requested key."""

from pathlib import Path

from soundness.key_binding.check import prepare
from soundness.levels.check_rust import replace_once

HERE = Path(__file__).resolve().parent


def receiver(compiler):
    projected = prepare(compiler)
    start = projected.index("use std::collections::BTreeSet;")
    end = projected.index("verus! {\nstruct FormationSignature", start)
    body = projected[start:end]
    binding = (HERE.parent / "key_binding/binding.rs.in").read_text(encoding="utf-8")
    if not projected.endswith(binding):
        raise ValueError("Review the receiver's independently selected theorem")
    body += binding
    body = replace_once(
        body, "view(&c,|h:H|foreign(a.initial,h))", "view(&c,|h:H|tree_at(&a.terms,h))"
    )
    body = body.replace(
        "initial_meanings((r->Ok_0).arena.initial)",
        "ready(&(r->Ok_0).arena,&(r->Ok_0).certificate)",
    )
    body = body.replace(
        "obeys_key_model::<H>(),syntax_key_laws()",
        "obeys_key_model::<Term>(),vstd::laws_eq::obeys_deep_eq::<Term>()",
    )
    body = body.replace(
        "budget:&mut Budget)",
        "budget:&mut Budget,summaries:&[(Option<u32>,Option<bool>)])",
    )
    body = replace_once(
        body,
        "    Ghost(wanted):Ghost<Judgment>",
        "    summaries:&[(Option<u32>,Option<bool>)],Ghost(wanted):Ghost<Judgment>",
    )
    body = replace_once(body, "grants,budget);", "grants,budget,summaries);")
    body = replace_once(
        body, "grants,budget,Ghost(carrier(", "grants,budget,summaries,Ghost(carrier("
    )
    body = replace_once(
        body,
        "    verify_mathematical_certificate(&mut decoded.arena, &decoded.certificate, budget)",
        "    let ghost before=decoded.arena.terms;\n    verify_mathematical_certificate(&mut decoded.arena, &decoded.certificate, budget,summaries)",
    )
    body = replace_once(
        body,
        "    check_grants(&decoded, granted_assumptions)",
        "    proof {keep_certificate(&before,&decoded.arena.terms,&decoded.certificate);}\n    check_grants(&decoded, granted_assumptions)",
    )
    return (HERE / "concrete_receiver.rs.in").read_text(encoding="utf-8") + "\n" + body
