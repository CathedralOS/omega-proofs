"""Bind accepted receiver calls to two statements recovered from their physical bytes."""

from pathlib import Path

from soundness.decoding.check import writer_header, writer_trailer
from soundness.decoding.general_writer import general_fragment
from soundness.decoding.read_certificate import project as complete_reader
from soundness.decoding.read_written import augment
from soundness.key_framing.source import reviewed_sources
from soundness.levels.check_rust import replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def attach(compiler, receiver):
    # Keep the receiver's parser. Strengthen that same reader for the writer's
    # row readback, and put both in the receiver's existing Verus scope.
    decoder = "fn decode_mathematical_certificate(bytes:&Vec<u8>)"
    before, after = receiver.split(decoder)
    envelope = reviewed_sources(compiler)["envelope"]
    codec = augment(before + writer_header(compiler) + "\n" + writer_trailer(envelope), compiler)
    # The nested universe proofs exceed the default solver budget in the
    # combined module with the complete reader and named definitions.
    codec = replace_once(codec, "    fn level(&mut self)->", "    #[verifier::rlimit(30)]\n    fn level(&mut self)->")
    codec = replace_once(codec, "proof fn level_prefix(", "#[verifier::rlimit(30)]\nproof fn level_prefix(")
    codec = complete_reader(codec + "\n" + general_fragment(compiler) + "\n}\n")
    code = codec.removesuffix("}\n") + decoder + after
    sibling_proof = (HERE.parent / "closure/sibling_recursors.rs.in").read_text(encoding="utf8")
    ordinals = "pub(super) closed spec fn dependencies(j:Judgment)->Set<u32>"
    code = replace_once(code, ordinals, sibling_proof + "\n" + ordinals)
    code = replace_once(code, "enum Syntax { Term(Option<Tree>), Decl(u32) }",
                        "pub(super) enum Syntax { Term(Option<Tree>), Decl(u32) }")
    abstract = """#[verifier::external_body]
fn encode_mathematical_certificate(a:&TermArena,c:&Certificate)->(r:Result<Vec<u8>,CodecError>)
    ensures r is Ok ==> structural_read((r->Ok_0)@)==Some(judgment(*a,*c))
{unimplemented!()}"""
    code = replace_once(code, abstract, (HERE / "physical_key.rs.in").read_text(encoding="utf8"))
    code = replace_once(code, "encode_mathematical_certificate(&value.arena,&value.certificate)",
                        "encode_general_certificate(&value.arena,&value.certificate)")
    # Naming the updated record lets the proof transfer both cloned vector
    # views before it passes the same roots to the writer.
    old_key = """    encode_mathematical_certificate(
        arena,
        &Certificate {
            term: certificate.expected,
            ..certificate.clone()
        },
    )"""
    new_key = """    let statement=Certificate {
            term: certificate.expected,
            ..certificate.clone()
        };
    proof {carrier_fields(arena,certificate,&statement);}
    encode_general_certificate(arena,&statement)"""
    code = replace_once(code, old_key, new_key)

    # Decoding establishes finite roots, while the caller chooses its own
    # arena. The carrier's proof slot is overwritten before either key write.
    requirements = {
        "decode_mathematical_certificate": "wire_platform(),",
        "mathematical_carrier_key": "wire_platform(),carrier_writable(arena,certificate),",
        "prepare_mathematical_proof_actual": "wire_platform(),",
        "verify_mathematical_proof_actual": "wire_platform(),",
        "verify_requested": "wire_platform(),",
        "verify_for_certificate": "wire_platform(),carrier_writable(arena,expected),",
    }
    for name in (
        "verify_atomic_request", "verify_empty_request", "verify_definition_empty_request",
    ):
        requirements[name] = "wire_platform(),carrier_writable(&chosen.arena,&chosen.certificate),"
    for name, extra in requirements.items():
        start = code.index("fn " + name + "(")
        stop = code.index("    ensures ", start)
        contract = code[start:stop]
        if "    requires " in contract:
            updated = replace_once(contract, "    requires ", "    requires " + extra + "\n        ")
        else:
            updated = contract + "    requires " + extra + "\n"
        code = code[:start] + updated + code[stop:]
    return code


def check(verus, compiler, out, receiver):
    check_projected(verus, out, attach(compiler, receiver))


def check_projected(verus, out, code):
    verify_case(verus, out, "physical_receiver", code)
    for name, before, after, diagnostic, function in (
        ("erase_key_arity", "term: certificate.expected,\n            ..certificate.clone()",
         "level_arity: 0, term: certificate.expected,\n            ..certificate.clone()",
         "postcondition not satisfied", "mathematical_carrier_key"),
        ("skip_empty_raw_key", "verify_mathematical_proof_actual(actual,source,key,grants,budget)?;",
         "if !key.is_empty() {verify_mathematical_proof_actual(actual,source,key,grants,budget)?;}",
         "assert(physical_statement(key@)==Some(carrier(j)))", "verify_physical_key"),
        ("read_receipt_instead_of_key", "parse_written_certificate(key,wanted)",
         "parse_written_certificate(certificate,wanted)", "precondition not satisfied", "read_verified_key"),
    ):
        verify_case(verus, out, name, replace_once(code, before, after), diagnostic, function=function)

    destination = "type_references(j.signature[b as int].ty)"
    source = "type_references(j.signature[a as int].ty)"
    guard = f"{destination}.subset_of({source})"
    for name, weakened in (
        ("reverse_recursor_references", f"{source}.subset_of({destination})"),
        ("ignore_recursor_references", "true"),
    ):
        verify_case(verus, out, name, replace_once(code, guard, weakened),
                    "assert(type_references(source).contains(n))", module="grant_walk", function="accounted_edge")
