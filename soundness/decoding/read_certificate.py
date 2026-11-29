"""Check successful, complete physical parsing of a writer's certificate bytes."""

import argparse
import subprocess
from pathlib import Path

from soundness.decoding.read_written import method, post
from soundness.levels.check_rust import VERUS, replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def project(verified):
    code = method(
        verified,
        "declaration_kind",
        "index",
        lambda s: post(
            s,
            "wire_kind(old(self).bytes@,old(self).pos as int).is_some() ==> r.is_ok()",
        ),
    )
    start = code.index("fn decoded_root(")
    stop = code.index("spec fn declaration_bytes(", start)
    root = post(
        code[start:stop],
        "valid_index(old(input).bytes@,old(input).pos as int,handles.len() as nat) ==> r.is_ok()",
    )
    code = code[:start] + root + code[stop:]
    start = code.index("fn parse_certificate(")
    stop = code.index("\n}", start) + 2
    parser = post(
        code[start:stop],
        """physical_statement(bytes@).is_some() ==> r.is_ok() &&
        (r matches Ok((d,remaining)) && remaining==0 && physical_statement(bytes@)==Some(parsed_judgment(d)))""",
    )
    parser = replace_once(
        parser,
        "let mut input=DecInput{bytes,pos:0};",
        """let ghost b=bytes@;
    let ghost enabled=physical_statement(b).is_some();
    let ghost s=choose|s:CompleteReceipt| describes_input(b,s);
    proof {if enabled {
        let d=choose|d:DecodedCertificate| read_certificate_bytes(d,b,b.len() as int);
        let (hs,ps,ds)=choose|hs:Seq<Handle>,ps:Seq<int>,ds:Seq<int>| certificate_bytes(d,b,b.len() as int,hs,ps,ds);
        assert(describes_input(b,(d,hs,ps,ds)));assert(describes_input(b,s));prepare_input(b,s);
    }}
    let mut input=DecInput{bytes,pos:0};""",
    )
    parser = replace_once(
        parser,
        "if input.octet()?!=magic[k]",
        """proof {if enabled {
            assert(b.take(10)[k as int]==b[k as int]);
            assert(magic@[k as int]==seq![80u8,83,73,67,79,82,69,0,5,0][k as int]) by {
                if k==0 {} else if k==1 {} else if k==2 {} else if k==3 {}
                else if k==4 {} else if k==5 {} else if k==6 {} else {}
            }
        }}
        if input.octet()?!=magic[k]""",
    )
    parser = replace_once(
        parser,
        "if input.octet()?!=5",
        """proof {if enabled {assert(b.take(10)[8]==b[8]);assert(b.take(10)[9]==b[9]);}}
    if input.octet()?!=5""",
    )
    parser = replace_once(
        parser,
        "let signature_count=input.count()?;",
        """proof {if enabled {
        table_prefix(&s.0.arena.terms,&arena.terms,s.1,handles@,s.2,rows,b,18,s.2.last(),sig,s.1.len());
    }}
    let signature_count=input.count()?;""",
    )
    parser = replace_once(
        parser,
        "signature.len()==i,",
        """enabled ==> input.pos==s.3[i as int],
            signature.len()==i,""",
    )
    parser = replace_once(
        parser,
        "let arity=input.word()?;",
        """proof {if enabled {
            assert(wire_declaration_at(s.0.certificate.signature@,b,s.1,s.3,i as int));
        }}
        let arity=input.word()?;""",
    )
    parser = replace_once(
        parser,
        "context.push(decoded_root",
        """proof {if enabled {
            assert(wire_context_at(s.0.certificate.context@,b,s.1,ctx+4,i as int));
        }}
        context.push(decoded_root""",
    )
    parser = replace_once(
        parser,
        "Ok((decoded,input.bytes.len()-input.pos))",
        """proof {if enabled {
        assert(read_certificate_bytes(decoded,b,input.pos as int));
        assert(read_certificate_bytes(s.0,b,b.len() as int));
        unique_receipt(s.0,decoded,b,b.len() as int,input.pos as int);
        physical_read_result(decoded,b);
    }}
    Ok((decoded,input.bytes.len()-input.pos))""",
    )
    definitions = (HERE / "read_certificate.rs.in").read_text(encoding="utf8")
    if not code.rstrip().endswith("}"):
        raise ValueError("Expected the complete general-writer Verus module")
    composition = (HERE / "writer_readback.rs.in").read_text(encoding="utf8")
    return (
        code[:start]
        + "#[verifier::rlimit(40)]\n"
        + parser
        + code[stop:].rstrip()[:-1]
        + "\n"
        + definitions
        + "\n"
        + composition
        + "\n}\n"
    )


def check_complete_readback(verus, out, general_source):
    complete = project(general_source)
    verify_case(verus, out, "complete_readback", complete)
    for name, original, mutation, func in (
        (
            "refuse_recursor_metadata",
            "3=>Ok(DeclarationKind::Recursor{inductive:self.word()?}),",
            "3=>Err(CodecError{}),",
            "DecInput::declaration_kind",
        ),
        (
            "require_declaration_body",
            "let body=match input.octet()? {0=>None,",
            "let body=match input.octet()? {0=>return Err(CodecError{}),",
            "parse_certificate",
        ),
        (
            "refuse_nonempty_context",
            "let mut context=Vec::with_capacity(context_count);",
            "if context_count>0 {return Err(CodecError{});} let mut context=Vec::with_capacity(context_count);",
            "parse_certificate",
        ),
        (
            "discard_parsed_certificate",
            "Some(parse_written_certificate(bytes,Ghost(goal)))",
            "None",
            "write_and_read_certificate",
        ),
    ):
        verify_case(
            verus,
            out,
            name,
            replace_once(complete, original, mutation),
            "error: postcondition not satisfied",
            function=func,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus")
    parser.add_argument(
        "--base",
        required=True,
        type=Path,
        help="general_writer.rs from the registered decoding suite",
    )
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    version = subprocess.check_output([args.verus, "--version"], text=True)
    if f"Version: {VERUS}" not in [line.strip() for line in version.splitlines()]:
        raise ValueError("Expected the pinned Verus compiler")
    check_complete_readback(args.verus, args.out, args.base.read_text(encoding="utf8"))
