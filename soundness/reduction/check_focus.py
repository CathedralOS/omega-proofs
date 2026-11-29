from pathlib import Path
import re

from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
KERNEL = Path("source-rust/subsystems/compiler/psi/semantics/proofs/mathematical")


def extract(compiler):
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf-8")
    conversion = (compiler / KERNEL / "conversion.rs").read_text(encoding="utf-8")
    enum = unique_match(term, r"(pub enum Term \{.*?\n\})")
    enum = replace_once(enum, "#[default]", "")
    layout = unique_match(term, r"\nterm_layout! \{(.*?)\n\}")
    rows = []
    for line in layout.strip().splitlines():
        row = re.fullmatch(r"\s*(\w+) \{ ([a-z_]+: \d+(?:, [a-z_]+: \d+)*) \}", line)
        if not row:
            raise ValueError(f"Unsupported term layout row: {line}")
        fields = [pair.split(": ")[0] for pair in row[2].split(", ")]
        rows.append("Term::" + row[1] + " { " + ", ".join(fields) + " } => seq![" +
                    ", ".join("*" + field for field in fields) + "],")
    body = unique_match(conversion, r"fn weak_head_focus\(node: &Term\) -> Option<\(TermHandle, usize\)> (\{.*?\n\})")
    template = (HERE / "focus.rs.in").read_text(encoding="utf-8")
    for key, value in [("@@TERM@@", enum), ("@@SLOTS@@", "\n".join(rows)), ("@@FOCUS@@", body)]:
        template = replace_once(template, key, value)
    return template


def check(verus, compiler, out):
    code = extract(compiler)
    verify_case(verus, out, "focus", code)
    changed = replace_once(code, "Some((*proof, 3))", "Some((*proof, 2))")
    verify_case(verus, out, "wrong_identity_slot", changed, "postcondition not satisfied")
