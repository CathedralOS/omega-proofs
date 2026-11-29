"""Connect concrete import and mutable kernel checking to the caller's requested key."""

from pathlib import Path

from soundness.key_binding.check import prepare
from soundness.key_framing import source as framing
from soundness.levels.check_rust import replace_once

HERE = Path(__file__).resolve().parent


def canonical_decoder(compiler, code):
    sources = framing.reviewed_sources(compiler)
    framing.envelope(sources["envelope"])
    body = framing.body(sources["wire"], "decode_canonical", "")
    body = replace_once(body, "let mut reader = Reader::new(bytes);", "")
    body = replace_once(
        body,
        "let value = decode(&mut reader)?;",
        "let (value,remaining)=parse_certificate(bytes)?;",
    )
    body = body.replace("reader.remaining()", "remaining")
    body = replace_once(
        body,
        "encode(&value)? != bytes",
        "diff_key(&encode_mathematical_certificate(&value.arena,&value.certificate)?,bytes.as_slice())",
    )
    body = replace_once(body, "CodecError::TrailingBytes(remaining)", "CodecError{}")
    body = replace_once(body, "CodecError::NonCanonicalEncoding", "CodecError{}")
    marker = "#[verifier::external_body]\nfn decode_mathematical_certificate("
    start = code.index(marker)
    end = code.index("{unimplemented!()}", start)
    contract = code[start:end].removeprefix("#[verifier::external_body]\n")
    parser = """#[verifier::external_body]
fn parse_certificate(_bytes:&Vec<u8>)->(r:Result<(DecodedCertificate,usize),CodecError>)
    ensures r matches Ok(pair) ==> ready(&pair.0.arena,&pair.0.certificate),
{unimplemented!()}
"""
    return (
        code[:start]
        + parser
        + contract
        + "{"
        + body
        + "}"
        + code[end + len("{unimplemented!()}") :]
    )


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
    return (
        (HERE / "concrete_receiver.rs.in").read_text(encoding="utf-8")
        + "\n"
        + canonical_decoder(compiler, body)
    )
