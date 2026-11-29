"""Connect concrete import and mutable kernel checking to the caller's requested key."""

from pathlib import Path

from soundness.decoding.check import fragment as decoded_parser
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
        "if encode(&value)? != bytes",
        "let encoded=encode_mathematical_certificate(&value.arena,&value.certificate)?;\n"
        "    if diff_key(&encoded,bytes.as_slice())",
    )
    body = replace_once(body, "CodecError::TrailingBytes(remaining)", "CodecError{}")
    body = replace_once(body, "CodecError::NonCanonicalEncoding", "CodecError{}")
    marker = "#[verifier::external_body]\nfn decode_mathematical_certificate("
    start = code.index(marker)
    end = code.index("{unimplemented!()}", start)
    contract = code[start:end].removeprefix("#[verifier::external_body]\n")
    body = replace_once(
        body,
        "Ok(value)",
        "proof {assert(encoded@==bytes@);physical_read_result(value,bytes@);}" + "\n    Ok(value)",
    )
    contract = replace_once(
        contract,
        "ensures r is Ok ==>",
        "ensures r is Ok ==> read_certificate_bytes(r->Ok_0,bytes@,bytes.len() as int) && physical_statement(bytes@)==Some(value(r->Ok_0)),\n"
        "        r is Ok ==>",
    )
    return (
        code[:start]
        + decoded_parser(compiler)
        + "\n"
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
    body = replace_once(
        body,
        "    verify_mathematical_certificate(&mut decoded.arena, &decoded.certificate, budget)",
        "    let ghost before=decoded.arena.terms;\n    verify_mathematical_certificate(&mut decoded.arena, &decoded.certificate, budget)",
    )
    body = replace_once(
        body,
        "    check_grants(&decoded, granted_assumptions)",
        "    proof {keep_certificate(&before,&decoded.arena.terms,&decoded.certificate);}\n    check_grants(&decoded, granted_assumptions)",
    )
    body = replace_once(
        body,
        "uninterp spec fn structural_read(bytes:Seq<u8>)->Option<Judgment>;",
        "spec fn structural_read(bytes:Seq<u8>)->Option<Judgment> {physical_statement(bytes)}",
    )
    body = replace_once(
        body,
        "type_identity@ == source && structural_read(certificate@)==Some(j)",
        "type_identity@ == source && physical_statement(certificate@)==Some(j) && structural_read(certificate@)==Some(j)",
    )
    return (
        (HERE / "concrete_receiver.rs.in").read_text(encoding="utf-8")
        + "\n"
        + canonical_decoder(compiler, body)
    )
