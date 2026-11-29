"""Verify left inverses of the PSICORE term rows used by a mathematical carrier key."""
from pathlib import Path
import os
import re
import subprocess

from soundness.levels.check_equality import RUST
from soundness.levels.check_rust import replace_once, unique_match
from soundness.reduction.check_focus import term_layout
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
WIRE = Path("source-rust/subsystems/compiler/psi/artifact/wire")


def row_table(compiler):
    text = (compiler / WIRE / "encoding.md").read_text(encoding="utf-8")
    table = text.split("<!-- certificate-term-tags -->", 1)[1].split("\n\n", 1)[0]
    rows = {}
    for tag, kind, words in re.findall(r"^\| (\d+) \| (\w+) \| (.*?) \|$", table, re.M):
        if kind in ("Sort", "Constant"):
            continue
        fields = ["index"] if kind == "Variable" else ([] if words == "—" else words.replace(" ", "_").split("_+_"))
        rows[kind] = (int(tag), fields)
    if len(rows) != 23:
        raise ValueError(f"Expected four unit rows, 18 child rows and the variable; got {list(rows)}")
    return rows


def row_proof(name, tag, fields, encoder, decoder):
    variable = name == "Variable"
    # The writer supplies each producer-local handle's previously assigned row.
    indices = [f if variable else f"rows@[{f} as int]" for f in fields]
    arguments = ", ".join(f + (":u32" if variable else ":TermHandle") for f in fields)
    constraints = "".join(f"        {f} < rows.len(), rows@[{f} as int] < handles.len(),\n"
                          for f in fields if not variable)
    words = "seq![" + ", ".join(indices) + "]"
    result = "Term::" + name
    if variable:
        result += "(index)"
    elif fields:
        result += " {" + ", ".join(f"{f}: handles@[rows@[{f} as int] as int]" for f in fields) + "}"
    encode = re.sub(r"index_of\((\w+)\)", r"rows[\1]", encoder)
    decode = decoder.replace("child(reader)", "child(reader, handles)")
    width = 1 + 4*len(fields)
    assertions = "\n".join(
        f"        assert(reader.bytes@.subrange(offset as int + {1+4*i}, offset as int + {5+4*i}) =~= le({idx}));"
        for i, idx in enumerate(indices))
    return f"""
fn roundtrip_{name.lower()}(node: &mut Writer, rows: &[u32], handles: &[TermHandle],
    suffix: &[u8]{", " if fields else ""}{arguments}) -> (result: Result<Term, CodecError>)
    requires
        old(node).bytes.len() as int + {width} + suffix.len() <= usize::MAX,
{constraints}    ensures
        final(node).bytes@ == old(node).bytes@ + frame({tag}u8, {words}) + suffix@,
        result == Ok({result}),
{{
    proof {{ reveal_with_fuel(field_bytes, 6); }}
    let offset = node.bytes.len();
    {encode};
    let end = node.bytes.len();
    node.bytes(suffix);
    let reader = &mut Reader {{bytes: node.bytes.as_slice(), offset}};
    proof {{
        lemma_auto_spec_u32_to_from_le_bytes();
{assertions}
    }}
    let value = match reader.u8()? {{
        {tag} => {decode},
        _ => return Err(CodecError::Invalid),
    }};
    assert(reader.offset == end);
    Ok(value)
}}
"""


def primitive_bodies(compiler):
    primitive = (compiler / WIRE.parent / "declaration-encoding/src/wire.rs").read_text(encoding="utf-8")
    headers = {
        "BYTES": r"pub fn bytes\(&mut self, bytes: &\[u8\]\)",
        "WRITE8": r"pub fn u8\(&mut self, value: u8\)",
        "WRITE32": r"pub fn u32\(&mut self, value: u32\)",
        "READ8": r"pub fn u8\(&mut self\) -> Result<u8, CodecError>",
        "READ32": r"pub fn u32\(&mut self\) -> Result<u32, CodecError>",
        "TAKE": r"pub fn take\(&mut self, len: usize\) -> Result<&'bytes \[u8\], CodecError>",
    }
    array = unique_match(primitive, r"pub fn array<const N: usize>\(&mut self\) -> Result<\[u8; N\], CodecError> (\{.*?^    \})")
    if "".join(array.split()) != "{self.take(N)?.try_into().map_err(|_|CodecError::UnexpectedEnd)}":
        raise ValueError("The slice-to-array adapter or its error handling changed")
    return {name: unique_match(primitive, header + r" (\{.*?^    \})") for name, header in headers.items()}


def prepare(compiler, expanded):
    enum, _ = term_layout(compiler)
    start = expanded.index("        fn encode_term_row(term: Term,")
    split = expanded.index("        pub(crate) fn decode_term(reader:", start)
    end = expanded.index("        pub fn encode_mathematical_certificate(", split)
    encoding, decoding = expanded[start:split], expanded[split:end]
    child = unique_match(decoding, r"\|reader: &mut Reader<'_>\| -> Result<TermHandle, CodecError>\s*(\{.*?^                    \});")
    declared = row_table(compiler)
    decoder_heads = re.findall(r"^                    (\d+) =>", decoding, re.M)
    if len(set(decoder_heads)) != len(decoder_heads) or len(decoder_heads) != 25:
        raise ValueError("Decoder tag set is ambiguous or has changed")
    if "match term {" not in encoding or not encoding.strip().endswith("Ok(())\n        }"):
        raise ValueError("The row encoder dispatch or final result changed")
    if not re.search(r"^            Ok\(match reader\.u8\(\)\? \{", decoding, re.M):
        raise ValueError("The decoder no longer dispatches on the next byte")
    heads = re.findall(r"^                    ([^\s]+) =>", decoding, re.M)
    if heads != decoder_heads + ["tag"]:
        raise ValueError("The decoder contains an unexpected pattern or wildcard")
    cases = []
    for name, (tag, fields) in declared.items():
        # Bind producer-local handles to their actual named pattern fields.
        pattern = ("(index)" if name == "Variable" else
                   (r"\s*\{\s*" + r",\s*".join(fields) + r"\s*\}") if fields else "")
        if name == "Variable":
            pattern = re.escape(pattern)
        arm = unique_match(encoding, rf"^                Term::{name}\b{pattern}\s*=>\s*(\{{.*?\}}|node\.u8\(\d+\)),?\s*$(?=\n                Term::|\n            \}})")
        outcome = unique_match(decoding, rf"^                    {tag} =>\s*(.*?)(?:,\s*|\s*)$(?=\n                    (?:\d+|tag) =>)")
        cases.append(row_proof(name, tag, fields, arm, outcome))
    code = (HERE / "rows.rs.in").read_text(encoding="utf-8")
    for name, text in {**primitive_bodies(compiler), "TERM": enum, "CHILD": child, "ROUNDTRIPS": "\n".join(cases)}.items():
        code = replace_once(code, "@@" + name + "@@", text)
    return code


def check(verus, compiler, out):
    env = dict(os.environ, RUSTC_BOOTSTRAP="1", RUSTUP_TOOLCHAIN=RUST)
    expanded = subprocess.check_output(
        ["mbx", "rustc", "-p", "terminal-wire", "--lib", "--", "-Zunpretty=expanded"],
        env=env, cwd=compiler, encoding="utf-8")
    code = prepare(compiler, expanded)
    verify_case(verus, out, "key_rows", code)
    controls = [
        ("collide_identity_with_reflexivity", "node.u8(14);", "node.u8(15);", "postcondition not satisfied"),
        ("omit_variable_index", "node.u32(index);", "node.u32(0);", "assertion failed"),
        ("repeat_identity_endpoint", "node.u32(rows[left]);", "node.u32(rows[right]);", "assertion failed"),
        ("swap_dependent_function_fields", "Term::Pi { domain, codomain }",
         "Term::Pi { domain: codomain, codomain: domain }", "postcondition not satisfied"),
        ("ignore_preceding_row_index", "handles.get(index)", "handles.get(0)", "postcondition not satisfied"),
    ]
    for name, before, after, diagnostic in controls:
        verify_case(verus, out, name, replace_once(code, before, after), diagnostic)
