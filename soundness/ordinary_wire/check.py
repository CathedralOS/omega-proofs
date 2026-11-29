"""Check that an ordinary projection of a completed physical read preserves its bytes."""

import argparse
import hashlib
import re
import subprocess
from pathlib import Path

from soundness.key.check import row_table
from soundness.key_framing.source import check_source
from soundness.levels.check_rust import VERUS, replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent

# Each field is an octet or a little-endian word. Both formal encoders must
# match every field of this schema; the receiver's physical decoder is separate.
ROWS = (
    ("var", "Var", ("i",), (1, "i")),
    ("univ", "Univ", ("l",), (2, 1, 1, "l")),
    ("name", "Name", ("i",), (20, "i", "zero")),
    ("pi", "Pi", ("a", "b"), (3, "a", "b")),
    ("lam", "Lam", ("a", "b"), (4, "a", "b")),
    ("app", "App", ("a", "b"), (5, "a", "b")),
)


def compact(text):
    return re.sub(r"\s+", "", text)


def check_schema(compiler):
    check_source(compiler)
    table = row_table(compiler)
    for constructor, tag, fields in (
        ("Variable", 1, ["index"]),
        ("Pi", 3, ["domain", "codomain"]),
        ("Lambda", 4, ["domain", "body"]),
        ("Apply", 5, ["function", "argument"]),
    ):
        if table[constructor] != (tag, fields):
            raise ValueError(f"Review the decoder fields of {constructor}")
    lean = (HERE / "OrdinaryWire.lean").read_text(encoding="utf8")
    verus = (HERE / "physical.rs.in").read_text(encoding="utf8")
    # Whitespace-free body of the pinned vstd bytes.rs, Git blob
    # 67ad63375ccb9062145ccfc5a7ef9f975730ab8a. The exported spec is closed.
    word_body = (
        verus.split("spec fn published_word", 1)[1].split("{", 1)[1].split("}", 1)[0]
    )
    if (
        hashlib.sha256(compact(word_body).encode()).hexdigest()
        != "b58cd18490f9f36b9d5dd165e8996cada01a180d8630ec515db07f2e67db34fe"
    ):
        raise ValueError("Review the pinned Verus little-endian word body")
    lean_rows, rust_rows = [], []
    for name, variant, args, fields in ROWS:
        tail = "tail"
        for field in reversed(fields):
            if isinstance(field, int):
                tail = f"{field} :: {tail}"
            else:
                inner = tail if tail == "tail" else f"({tail})"
                tail = f"word.put {'0' if field == 'zero' else field} {inner}"
        lean_rows.append(f"| .{name} {' '.join(args)} => {tail}")
        literals = [str(t) for t in fields if isinstance(t, int)]
        octets = f"seq![{literals[0]}u8{''.join(',' + n for n in literals[1:])}]"
        words = [
            f"le_word({'0' if t == 'zero' else t})"
            for t in fields
            if isinstance(t, str)
        ]
        rust_args = ("i",) if name == "univ" else args
        expr = "+".join([octets, *words])
        if name == "univ":
            expr = expr.replace("le_word(l)", "le_word(i)")
        rust_rows.append(f"OrdinaryRow::{variant}({','.join(rust_args)})=>{expr},")
    lean_body = (
        lean.split("def rowPut", 1)[1]
        .split("match r with", 1)[1]
        .split("def two", 1)[0]
    )
    rust_body = (
        verus.split("spec fn ordinary_row_bytes", 1)[1]
        .split("match q {", 1)[1]
        .split("}", 1)[0]
    )
    if compact(lean_body) != compact("".join(lean_rows)) or compact(
        rust_body
    ) != compact("".join(rust_rows)):
        raise ValueError("The ordinary row encoder differs from the common byte layout")

    # Compare the *proved* Lean layout to the Verus postcondition. These
    # names describe the very same sequence of octets on the two sides.
    envelope = (
        ("magic", "seq![80u8,83,73,67,79,82,69,0,5,0]"),
        ("wordBytes 0", "le_word(0)"),
        (
            "wordBytes ⟨x.rows.val.length,x.rows.property⟩",
            "le_word(q.rows.len() as u32)",
        ),
        ("x.rows.val.flatMap rowChunk", "row_sequence(q.rows)"),
        (
            "wordBytes ⟨x.decls.val.length,x.decls.property⟩",
            "le_word(q.declarations.len() as u32)",
        ),
        ("x.decls.val.flatMap declChunk", "decl_sequence(q.declarations)"),
        ("wordBytes 0", "le_word(0)"),
        ("wordBytes x.witness", "le_word(q.witness)"),
        ("wordBytes x.expected", "le_word(q.expected)"),
    )
    lhs = (
        lean.split("theorem byte_layout", 1)[1]
        .split("bytes x =", 1)[1]
        .split(":= by", 1)[0]
    )
    rhs = verus.split("spec fn ordinary_bytes", 1)[1].split("{", 1)[1].split("}", 1)[0]
    if compact(lhs) != compact("++".join(x for x, _ in envelope)) or compact(
        rhs
    ) != compact("+".join(y for _, y in envelope)):
        raise ValueError("The certificate fields differ in width or order")
    for src, required in (
        (
            lean,
            "declChunk d = wordBytes 0 ++ wordBytes d.1 ++ match d.2 with | none => [0,0] | some h => [1] ++ wordBytes h ++ [0] := by",
        ),
        (
            verus,
            "ordinary_decl_bytes(d:OrdinaryDecl)->Seq<u8> { le_word(0)+le_word(d.0)+match d.1 { None=>seq![0u8,0], Some(x)=>seq![1u8]+le_word(x)+seq![0u8], } }",
        ),
    ):
        if compact(required) not in compact(src):
            raise ValueError("Review ordinary declaration arity, type, body and kind")
    target = ("variable", "sort", "constant", "pi", "lambda", "apply")
    scoped_rows = [
        f"| .{name} {' '.join(args)} => .{constructor} {' '.join(x + '.val' for x in args)}"
        for (name, _, args, _), constructor in zip(ROWS, target, strict=True)
    ]
    scoped = (
        lean.split("def toTermRow", 1)[1]
        .split("TermRow Nat", 1)[1]
        .split("def rowPut", 1)[0]
    )
    if compact(scoped) != compact("".join(scoped_rows)):
        raise ValueError("Review the translation into StoredGraph term handles")


def check(verus, compiler, out, base):
    from soundness.decoding.check import fragment

    version = subprocess.check_output([verus, "--version"], text=True)
    if f"Version: {VERUS}" not in [line.strip() for line in version.splitlines()]:
        raise ValueError("Expected the pinned Verus release")
    check_schema(compiler)
    if fragment(compiler) not in base or not base.rstrip().endswith("}"):
        raise ValueError("Expected the physical reader extracted from this compiler")
    code = (
        base.rstrip()[:-1]
        + (HERE / "physical.rs.in").read_text(encoding="utf8")
        + "\n}\n"
    )
    verify_case(verus, out, "ordinary_wire", code)
    for name, old, new, target in (
        (
            "reverse_pi_fields",
            "Some(OrdinaryRow::Pi(left,right))",
            "Some(OrdinaryRow::Pi(right,left))",
            "ordinary_row_exact",
        ),
        (
            "use_witness_root",
            "expected:wire_word(b,ds.last()+8)",
            "expected:wire_word(b,ds.last()+4)",
            "ordinary_receipt",
        ),
    ):
        verify_case(
            verus,
            out,
            name,
            replace_once(code, old, new),
            "error: assertion failed",
            function=target,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus")
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument(
        "--base", required=True, type=Path, help="generated decoded_arena.rs"
    )
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    check(args.verus, args.compiler, args.out, args.base.read_text(encoding="utf8"))
