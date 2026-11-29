"""Read the bytes emitted and decoded by the pinned Rust codec in the Lean model."""

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check_theorems(run):
    for name, source in (
        ("Table", HERE.parent / "key_table" / "Table.lean"),
        ("Framing", HERE.parent / "key_framing" / "Framing.lean"),
        ("OrdinaryWire", HERE / "OrdinaryWire.lean"),
    ):
        status, report = run(name, source.read_text(encoding="utf8"))
        if status or "sorryAx" in report:
            raise RuntimeError(report)
    for theorem in (
        "scan_bytes",
        "same_input",
        "word_layout",
        "decl_layout",
        "byte_layout",
        "authorized_from_wire",
        "wire_grants",
    ):
        expected = ["propext", "Quot.sound"]
        if theorem not in ("word_layout", "decl_layout", "byte_layout"):
            expected.insert(1, "Classical.choice")
        name = "Omega.Strengthening.OrdinaryWire." + theorem
        deps = re.findall(
            rf"^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]$",
            report,
            re.MULTILINE,
        )
        if len(deps) != 1 or [v.strip() for v in deps[0].split(",")] != expected:
            raise ValueError(report)
    src = (HERE / "OrdinaryWire.lean").read_text(encoding="utf8")
    old, new = "Input.mk rows decls w e", "Input.mk rows decls e w"
    if src.count(old) != 1:
        raise ValueError("Review the original witness and expected type handles")
    status, report = run("ReverseWireRoots", src.replace(old, new))
    proof = src.split("theorem scan_bytes", 1)[1].split("theorem same_input", 1)[0]
    line = src[: src.index("theorem scan_bytes")].count("\n") + 1
    if not status or not any(
        f".lean:{i}:" in report for i in range(line, line + len(proof.splitlines()))
    ):
        raise ValueError(report)


REFUSED = (
    "boolean",
    "certificate_arity",
    "open_context",
    "declaration_arity",
    "inductive",
    "constructor",
    "recursor",
    "level_instance",
    "strict_sort",
    "level_parameter",
)


def check_examples(run, compiler, out):
    from soundness.receiver.example import run_example

    report = run_example(compiler, out, "ordinary_wire")
    (out / "ordinary_wire_examples.log").write_text(report, encoding="utf8")
    fixtures = re.findall(r"^ordinary-wire (\w+) ([0-9a-f]+)$", report, re.MULTILINE)
    if sorted(k for k, _ in fixtures) != sorted(("alias", "unbound", *REFUSED)):
        raise ValueError(report)
    lines = [
        "import OrdinaryWire",
        "open Omega.Strengthening Omega.Strengthening.OrdinaryWire",
        "namespace Omega.OrdinaryWireExamples",
    ]
    for key, hexbytes in fixtures:
        lines.append(
            f"private def {key}Bytes : Bytes := {list(bytes.fromhex(hexbytes))}"
        )
    lines.extend(
        [
            """
private def aliasShape : Bool := Id.run do
  let some raw := scan aliasBytes | return false
  let some r := StoredGraph.reconstruct raw | return false
  match r.witness,r.expected,StoredGraph.signature r.graph 2 with
  | .const 0,.const 2,some ⟨.univ 259,some (.app (.lam (.pi (.univ 258) (.var a))
      (.pi (.univ 258) (.var b))) (.const 1))⟩ => return a.val == 0 && b.val == 0
  | _,_,_ => return false
example : aliasShape = true := by decide
example : ((scan aliasBytes).bind (fun raw => StoredGraph.authorized raw 80 [0,1])).isSome := by decide
example : ((scan aliasBytes).bind (fun raw => StoredGraph.authorized raw 80 [0])).isNone := by decide
example : ((scan aliasBytes).bind (fun raw => StoredGraph.authorized raw 80 [1])).isNone := by decide
example : (scan unboundBytes).isSome ∧ ((scan unboundBytes).bind StoredGraph.reconstruct).isNone := by decide
example : (scan (aliasBytes ++ [0])).isNone := by decide
""",
            *(f"example : (scan {key}Bytes).isNone := by decide" for key in REFUSED),
            "end Omega.OrdinaryWireExamples",
        ]
    )
    status, report = run("OrdinaryWireExamples", "\n".join(lines))
    if status or "sorryAx" in report:
        raise RuntimeError(report)
