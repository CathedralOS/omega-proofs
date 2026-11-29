"""Specialize the canonical certificate encoder at two concrete one-byte roots."""
from pathlib import Path
import re

from soundness.application.check import change, one
from soundness.key_framing.source import audit, reviewed_sources
from soundness.receiver.example import run_example
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def attach(source, compiler):
    reviewed = reviewed_sources(compiler)
    audit(reviewed)
    wire = reviewed["envelope"]
    unit_rows = one(wire, r"simple_math_terms!\s*\{\s*unit:\s*\[([^\]]+)\],")
    tags = {name: value for value, name in re.findall(r"(\d+)\s*=>\s*(\w+)", unit_rows)}
    specialized = (HERE / "tiny_writer.rs.in").read_text(encoding="utf8")
    for name, tag in (("Two", "TWO"), ("TwoZero", "ZERO"), ("TwoOne", "ONE"), ("Empty", "EMPTY")):
        specialized = change(specialized, "@@" + tag + "@@", tags[name])
    code = change(source, "uninterp spec fn structural_read(bytes:Seq<u8>)->Option<Judgment>;",
                  """uninterp spec fn other_wire_read(bytes:Seq<u8>)->Option<Judgment>;
spec fn structural_read(bytes:Seq<u8>)->Option<Judgment> {
    match tiny_read(bytes) {Some(j)=>Some(j),None=>other_wire_read(bytes)}
}""")
    before = """#[verifier::external_body]
fn encode_mathematical_certificate(a:&TermArena,c:&Certificate)->(r:Result<Vec<u8>,CodecError>)
    ensures r is Ok ==> structural_read((r->Ok_0)@)==Some(judgment(*a,*c))
{unimplemented!()}"""
    rest = change(before, "fn encode_mathematical_certificate", "fn encode_other_certificate")
    rest = change(rest, "    ensures", "    requires !tiny_shape(judgment(*a,*c))\n    ensures")
    code = change(code, before, rest + "\n" + specialized)
    return code + "\nverus! {\n" + (HERE / "tiny_requested.rs.in").read_text(encoding="utf8") + "\n}\n"


def check_controls(verus, compiler, program, out):
    for label, before, after, expected, function in (
        ("wrong_expected_root", "tiny_word(&mut bytes,expected_index);",
         "tiny_word(&mut bytes,0);", "assert(bytes@ =~= tiny_frame(w,t))", "tiny_encode"),
        ("read_witness_as_goal", "else {bytes[19]};", "else {w};",
         "tiny_read(tiny_frame(w,t))==Some(tiny_judgment(w,t))", "tiny_frame_read"),
        ("bypass_tiny_writer", "if c.level_arity==0 && c.signature.len()==0",
         "if false && c.level_arity==0 && c.signature.len()==0", "encode_other_certificate(a,c)", "encode_mathematical_certificate"),
    ):
        verify_case(verus, out, label, change(program, before, after), expected, function=function)
    observed = run_example(compiler, out, "tiny_key_bytes")
    (out / "compiled.log").write_text(observed, encoding="utf8")
    if "Tiny keys: all 16 wire shapes, four shared roots and receiver controls matched." not in observed.splitlines():
        raise ValueError(observed)


def check(verus, compiler, receiver, out):
    program = attach(receiver, compiler)
    verify_case(verus, out, "tiny_receiver", program)
    check_controls(verus, compiler, program, out)
