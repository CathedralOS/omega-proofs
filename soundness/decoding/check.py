"""Verify construction of the concrete term arena and all decoded certificate roots."""

import argparse
import re
import subprocess
from pathlib import Path

from soundness.arena.check import reviewed
from soundness.key.check import row_table
from soundness.key_framing import source as framing
from soundness.levels.check_rust import VERUS, replace_once, reviewed_source
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def fragment(compiler):
    # Reuse the complete-body comparisons for the byte readers, constructor
    # envelope, declaration kinds and root accessor, on the repository pin.
    compiler = Path(compiler)
    framing.check_source(compiler)
    term = reviewed_source(compiler)
    storage = reviewed(compiler)["arena.rs"]
    framing.contains(
        "term arena initializer",
        term,
        "pub fn new() -> Self { Self { terms: Arena::new(), binding_requirements: Vec::new(), } }",
    )
    storage = storage[
        storage.index(
            "    pub fn new() -> Self {\n        Self::with_capacity_and_generation(0, 1)"
        ) :
    ]
    framing.contains(
        "arena fresh generation",
        storage,
        "pub fn new() -> Self { Self::with_capacity_and_generation(0, 1) } pub fn with_generation(generation: u32)",
    )
    framing.contains(
        "fresh metadata",
        storage,
        """
        items: Vec::with_capacity(capacity), slot_metadata: None, active_count: 0,
        fresh_generation: generation, fresh: true, implicit_slot_metadata: true,
        revision: RevisionStamp::unstamped(), rewrite_revision: 0,""",
    )
    src = (compiler / framing.ARTIFACT / framing.BLOBS["envelope"][0]).read_text(
        encoding="utf-8"
    )
    framing.contains(
        "prefix child lookup",
        src,
        """
        let child = |reader: &mut Reader<'_>| -> Result<TermHandle, CodecError> {
            let index = usize::try_from(reader.u32()?).map_err(|_| {
                CodecError::MalformedMathematicalCertificate("term child index too large")
            })?; handles.get(index).copied().ok_or(CodecError::MalformedMathematicalCertificate(
                "term child does not precede its parent",),) };""",
    )
    framing.contains(
        "decoded constructor arms",
        src,
        """
        Ok(match reader.u8()? { 1 => Term::Variable(reader.u32()?),
        2 => Term::Sort(decode_sort(reader)?), 20 => Term::Constant {
            declaration: reader.u32()?, levels: decode_counted(reader, decode_level)?, },
        $($u_tag => Term::$u_var,)* $($h_tag => { $(let $field = child(reader)?;)+
            Term::$h_var { $($field),+ } })*
        tag => return Err(CodecError::InvalidTag("MathematicalTerm", tag)), })""",
    )
    unit, compounds = re.findall(
        r"simple_math_terms!\s*\{\s*unit:\s*\[(.*?)\],\s*handles:\s*\[(.*?)\]\s*,?\s*\}",
        src,
        re.DOTALL,
    )[0]
    rows = row_table(compiler)
    # The wire table specifies the tag and field order independently of
    # the macro-generated reader. Each field indexes the caller's prefix.
    payloads = []
    for variant, (tag, fields) in rows.items():
        if variant == "Variable":
            payloads.append(
                f"Term::Variable(i)=>b[p]=={tag} && end==p+5 && i==wire_word(b,p+1),"
            )
        elif not fields:
            payloads.append(f"Term::{variant}=>b[p]=={tag} && end==p+1,")
        else:
            checks = " && ".join(
                f"wire_handle(b,p+{1 + 4 * i},handles,{field})"
                for i, field in enumerate(fields)
            )
            payloads.append(
                f"Term::{variant}{{{','.join(fields)}}}=>"
                f"b[p]=={tag} && end==p+{1 + 4 * len(fields)} && {checks},"
            )
    row_bytes = (
        """spec fn row_bytes(t:Term,b:Seq<u8>,p:int,end:int,handles:Seq<Handle>)->bool {
        0<=p && p<end && end<=b.len() && match t {
            Term::Sort(s)=> b[p]==2 && b.take(end)==b.take(p+1)+sort_wire(s),
            Term::Constant{declaration,levels}=> b[p]==20 && p+9<=end && levels.len()<=u32::MAX && declaration==wire_word(b,p+1) &&
                b.take(end)==b.take(p+5)+vstd::bytes::spec_u32_to_le_bytes(levels.len() as u32)+level_list_bytes(levels@),
            Term::Dummy=>false,
    """
        + "\n".join(payloads)
        + "} }"
    )
    arms = []
    readers = []
    described = set()
    for tag, name in re.findall(r"(\d+)\s*=>\s*(\w+)", unit):
        if rows[name] != (int(tag), []):
            raise ValueError("Unexpected unit row")
        described.add(name)
        arms.append(f"{tag}=>Ok(Term::{name}),")
    for tag, name, names in re.findall(r"(\d+)\s*=>\s*(\w+)\s*\{([^}]+)\}", compounds):
        fields = [f.strip() for f in names.split(",")]
        if rows[name] != (int(tag), fields):
            raise ValueError(f"Unexpected ordered child fields for {name}")
        described.add(name)
        reads = " ".join(f"let {f}=self.index(handles)?;" for f in fields)
        cases = " ".join(
            f"if k=={i} {{assert(edges(&term)[k].0=={f});}}"
            for i, f in enumerate(fields)
        )
        arms.append(f"{tag}=>self.read_{name.lower()}(handles),")
        payload = " && ".join(
            f"wire_handle(old(self).bytes@,old(self).pos as int+{4 * i},handles@,{field})"
            for i, field in enumerate(fields)
        )
        readers.append(f"""
    fn read_{name.lower()}(&mut self,handles:&[Handle])->(r:Result<Term,CodecError>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).bytes==old(self).bytes,
            r matches Ok(t) ==> final(self).pos==old(self).pos+{4 * len(fields)}
                && match t {{Term::{name}{{{",".join(fields)}}}=>{payload},_=>false}},
            r matches Ok(t) ==> decoded_row(&t,handles@),
    {{
        {reads}
        let term=Term::{name}{{{",".join(fields)}}};
        proof {{ reveal(edges);
            assert forall|k:int| 0<=k<edges(&term).len() implies handles@.contains(#[trigger] edges(&term)[k].0) by {{ {cases} }}
        }}
        Ok(term)
    }}""")
    if described != set(rows) - {"Variable"}:
        raise ValueError("Incomplete decoded node tags")
    code = replace_once(
        (HERE / "parser.rs.in").read_text(encoding="utf-8"), "@@ROWS@@", "\n".join(arms)
    )
    code = replace_once(code, "@@READERS@@", "\n".join(readers))
    code = replace_once(code, "@@ROW_PAYLOADS@@", row_bytes)
    machine = framing.body(src, "decode_level")
    machine = machine[machine.index("let mut frames = Vec::new();") :]
    machine = (
        machine.replace("Frame::", "DecFrame::")
        .replace("reader.u8()", "self.octet()")
        .replace("reader.u32()", "self.word()")
    )
    machine = replace_once(
        machine,
        'tag => return Err(CodecError::InvalidTag("MathematicalLevel", tag)),',
        "_ => return Err(CodecError{}),",
    )
    machine = replace_once(
        machine,
        "let mut frames",
        "broadcast use vstd::seq_lib::group_seq_properties;\n        let mut frames",
    )
    start = "self.valid(),self.bytes==old(self).bytes,self.pos>=old(self).pos,"
    prefix = "old(self).consumed()+open_level_bytes(frames@)"
    machine = replace_once(
        machine,
        "loop {\n            let mut value",
        f"loop invariant {start} self.consumed()=={prefix}, {{\n            let mut value",
    )
    machine = replace_once(
        machine,
        "loop {\n                match frames.pop()",
        f"loop invariant_except_break {start} self.consumed()=={prefix}+level_bytes(value), "
        f"ensures {start} self.consumed()=={prefix}, {{\n"
        "                let ghost prior=frames@;\n                match frames.pop()",
    )
    for frame in ("Successor", "MaximumLeft", "MaximumRight(value)"):
        line = f"frames.push(DecFrame::{frame});"
        machine = replace_once(
            machine,
            line,
            "let ghost earlier=frames@; "
            + line
            + " assert(frames@.drop_last() =~= earlier);",
        )
    machine = replace_once(
        machine,
        "None => return Ok(value),",
        "None => {assert(prior.len()==0); return Ok(value);},",
    )
    for variant in ("Successor", "MaximumRight(left)"):
        arm = f"Some(DecFrame::{variant}) => "
        if variant == "Successor":
            machine = replace_once(
                machine,
                arm + "value = Level::Successor(Box::new(value)),",
                arm
                + "{assert(prior.drop_last() =~= frames@); value = Level::Successor(Box::new(value));},",
            )
        else:
            machine = replace_once(
                machine, arm + "{", arm + "{assert(prior.drop_last() =~= frames@);"
            )
    machine = replace_once(
        machine,
        "Some(DecFrame::MaximumLeft) => {",
        "Some(DecFrame::MaximumLeft) => { assert(prior.drop_last() =~= frames@);",
    )
    skeleton = []
    cases = []
    for name, (tag, fields) in rows.items():
        if name == "Variable":
            skeleton.append(f"{tag}=>Term::Variable(0),")
            cases.append("Term::Variable(_)=>{},")
        elif fields:
            assignments = ",".join(field + ":h" for field in fields)
            skeleton.append(f"{tag}=>Term::{name}{{{assignments}}},")
            cases.append(
                f"Term::{name}{{..}}=>"
                + """{
                assert forall|i:int| 0<=i<edges(&t).len() implies
                    wire_handle(b,p+1+4*i,hs,#[trigger] edges(&t)[i].0) by {
                    if i==0 {} else if i==1 {} else if i==2 {} else {}
                }
                assert(binder_counts(t) =~= binder_counts(skeleton(b[p])));
            },"""
            )
        else:
            skeleton.append(f"{tag}=>Term::{name},")
            cases.append(f"Term::{name}=>{{}},")
    cases.append("Term::Sort(_)|Term::Constant{..}|Term::Dummy=>{},")
    unique = (HERE / "uniqueness.rs.in").read_text(encoding="utf8")
    unique = replace_once(unique, "@@SKELETON@@", "\n".join(skeleton))
    unique = replace_once(unique, "@@ALIGN_ARMS@@", "\n".join(cases))
    return replace_once(code, "@@LEVEL@@", machine) + "\n" + unique


def writer_header(compiler):
    # The framing check in fragment pins the byte writes. Use the independent
    # row table for every fixed-width child field when its buffer moves.
    arms = []
    for name, (_, fields) in row_table(compiler).items():
        if name == "Variable":
            arms.append("Term::Variable(_)=>{move_word(b,p,e,c,q,1);},")
        elif fields:
            words = " ".join(
                f"move_word(b,p,e,c,q,{1 + 4 * i});" for i in range(len(fields))
            )
            arms.append(f"Term::{name}{{..}}=>{{{words}}},")
        else:
            arms.append(f"Term::{name}=>{{}},")
    template = (HERE / "relocation.rs.in").read_text(encoding="utf8")
    return replace_once(template, "@@RELOCATE@@", "\n".join(arms))


def check(verus, compiler, out, base):
    version = subprocess.check_output([verus, "--version"], text=True)
    if f"Version: {VERUS}" not in [line.strip() for line in version.splitlines()]:
        raise ValueError("Expected the pinned Verus compiler")
    # The receiver supplies the concrete arena, tree semantics, and its
    # certificate record types. Its checker is independent of this parser.
    code = Path(base).read_text(encoding="utf-8")
    marker = "struct CodecError {}"
    prelude, _ = code.split(marker, 1)
    model = (
        prelude
        + marker
        + "\n"
        + fragment(compiler)
        + "\n"
        + writer_header(compiler)
        + "\n}\n"
    )
    verify_case(verus, out, "decoded_arena", model)
    for name, old, new, function in (
        (
            "write_arity_as_table_count",
            "let count_bytes=count.to_le_bytes();",
            "let count_bytes=arity.to_le_bytes();",
            "write_table_header",
        ),
        (
            "omit_encoded_table",
            "bytes.extend_from_slice(nodes.as_slice());",
            "bytes.extend_from_slice(&[]);",
            "write_table_header",
        ),
        (
            "unrepresented_child",
            "Some(h)=>Ok(*h)",
            "Some(_h)=>Ok(Handle{arena_index:0,generation:0})",
            "decoded_lookup",
        ),
        (
            "wrong_index",
            "handles.get(index)",
            "handles.get(0)",
            "decoded_lookup",
        ),
        (
            "publish_dummy",
            "10=>Ok(Term::Two),",
            "10=>Ok(Term::Dummy),",
            "DecInput::node",
        ),
        (
            "swap_pi_children",
            "let domain=self.index(handles)?; let codomain=self.index(handles)?;\n        let term=Term::Pi",
            "let codomain=self.index(handles)?; let domain=self.index(handles)?;\n        let term=Term::Pi",
            "DecInput::read_pi",
        ),
        (
            "change_universe_parameter",
            "2 => Level::Parameter(self.word()?),",
            "2 => Level::Constant(self.word()?),",
            "DecInput::level",
        ),
        (
            "swap_inductive_counts",
            "num_params:self.word()?,num_constructors:self.word()?",
            "num_constructors:self.word()?,num_params:self.word()?",
            "DecInput::declaration_kind",
        ),
        (
            "forged_expected",
            "context,term,expected}",
            "context,term,expected:(0,0)}",
            "parse_certificate",
        ),
    ):
        verify_case(
            verus,
            out,
            name,
            replace_once(model, old, new),
            {
                "change_universe_parameter": "invariant not satisfied",
                "omit_encoded_table": "assert(nodes@.subrange(0,nodes.len() as int)",
                "write_arity_as_table_count": "wire_word(b@,14)==count",
                "forged_expected": "assert(certificate_bytes(decoded",
            }.get(name, "error: postcondition not satisfied"),
            function=function,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus")
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--base", type=Path, required=True)
    args = parser.parse_args()
    check(args.verus, args.compiler, args.out, args.base)
