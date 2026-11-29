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
        readers.append(f"""
    fn read_{name.lower()}(&mut self,handles:&[Handle])->(r:Result<Term,CodecError>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).bytes==old(self).bytes,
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
    machine = machine.replace(
        "loop {", "loop invariant self.valid(),self.bytes==old(self).bytes, {"
    )
    return replace_once(code, "@@LEVEL@@", machine)


def check(verus, compiler, out, base):
    version = subprocess.check_output([verus, "--version"], text=True)
    if f"Version: {VERUS}" not in [line.strip() for line in version.splitlines()]:
        raise ValueError("Expected the pinned Verus compiler")
    # The receiver supplies the concrete arena, tree semantics, and its
    # certificate record types. Its checker is independent of this parser.
    code = Path(base).read_text(encoding="utf-8")
    marker = "struct CodecError {}"
    prelude, _ = code.split(marker, 1)
    model = prelude + marker + "\n" + fragment(compiler) + "\n}\n"
    verify_case(verus, out, "decoded_arena", model)
    for name, old, new, function in (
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
            "error: postcondition not satisfied",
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
