"""Check public typed conversion through its first shortcuts and head-comparison handoff."""

import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
from soundness.verus_run import verify_case

KERNEL = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/"
BLOBS = {
    "typing.rs": "99ef6a0c808e3b5e069b835c683835b50e700ef7",
    "term.rs": "7e6eba1ae313e134feae22aefa0662d68a3526f0",
    "conversion.rs": "06cc1e6df24b6b85cf3d4898899836bc62d2b107",
}
VERUS = "0.2026.11.22.1ce6a59"


def one(s, pat):
    matches = re.findall(pat, s, re.DOTALL | re.MULTILINE)
    if len(matches) != 1:
        raise ValueError(f"Expected one match for {pat}, got {len(matches)}")
    return matches[0]


def replace(s, old, new):
    if s.count(old) != 1:
        raise ValueError(f"Expected one occurrence: {old!r}")
    return s.replace(old, new)


def read(compiler):
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    rev = (ROOT / "omega-revision").read_text().strip()
    if git("rev-parse", "HEAD") != rev:
        raise ValueError("Omega checkout differs from pin")
    result = {}
    for name, blob in BLOBS.items():
        path = KERNEL + name
        if (
            git("rev-parse", rev + ":" + path) != blob
            or git("hash-object", "--path", path, path) != blob
        ):
            raise ValueError(f"unexpected Rust source: {path}")
        result[name] = (compiler / path).read_text(encoding="utf-8")
    return result


def compact(s):
    return re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", s))


def require(s, needle):
    if compact(s).count(compact(needle)) != 1:
        raise ValueError(f"Missing source operation: {needle}")


def generate(src):
    t = src["typing.rs"]
    c = src["conversion.rs"]
    term = src["term.rs"]
    require(
        c,
        "convertible_retaining(arena, context, left, right, shared_type, budget, &|_| false)",
    )
    require(
        c,
        "super::typing::convert_retaining(arena, context, left, right, shared_type, budget, retained)",
    )
    require(
        t,
        "judgments::convert(arena, context, left, right, shared_type, budget, retained)",
    )
    entry = one(
        t, r"pub\(super\) fn convert\(.*?-> Result<bool, CoreError> (\{.*?^    \})"
    )
    call = one(
        entry,
        r"drive\(arena, context, Operation::(CheckConversion|Convert)\(query\), budget\)",
    )
    require(
        entry,
        "let query = comparison::Query { terms: comparison::Terms { left, right }, shared_type, retained, };",
    )
    require(
        t,
        "Operation::CheckConversion(query) => { pending.push(Pending::ConversionType(query));",
    )
    typed_infer = one(
        t,
        r"Operation::CheckConversion\(query\) => \{\s*pending\.push\(Pending::ConversionType\(query\)\);\s*current = Operation::Infer\((query\.[a-z_.]+)\);\s*continue;\s*\}",
    )
    require(
        t,
        """Operation::Convert(query) => {pending.push(Pending::ConversionScope { prefix: context.bindings.len(),});
        pending.push(Pending::Conversion(comparison::Work::SharedSort(query))); current = Operation::Infer(query.shared_type); continue;}""",
    )

    def frame(name, ending):
        return one(
            t,
            r"Some\(Pending::"
            + name
            + r"\b[^=]*?\) => \{(.*?)^                    \}"
            + ending,
        )

    type_arm = frame("ConversionType", r"\s*Some\(Pending::ConversionLeft")
    left_arm = frame("ConversionLeft", r"\s*Some\(Pending::ConversionRight")
    right_arm = frame("ConversionRight", r"\s*Some\(Pending::ConversionScope")

    def operands(arm, prefix):
        if compact(arm) == compact(prefix + "value = JudgmentValue::Checked;"):
            return None, None
        expected = """current = Operation::CheckFormed {term: TERM,expected: TY,sort: Some(sort),};break;"""
        pattern = re.escape(compact(prefix + expected))
        for k in ("TERM", "TY"):
            pattern = pattern.replace(
                k, r"(?P<" + k + r">query\.(?:terms\.(?:left|right)|shared_type))"
            )
        m = re.fullmatch(pattern, compact(arm))
        if not m:
            raise ValueError("unsupported operand scheduling arm")
        return m["TERM"], m["TY"]

    left, expected_l = operands(
        type_arm,
        """let shared_sort=weak_head_normalize(arena,context.signature(),value.require_inferred(),budget,)?;
        let sort=inferred_sort(arena,&context,query.shared_type,shared_sort,budget)?;
        pending.push(Pending::ConversionLeft {query,sort:sort.clone(),shared_sort,});""",
    )
    right, expected_r = operands(
        left_arm,
        """value.require_checked(); pending.push(Pending::ConversionRight {query,shared_sort});""",
    )
    saved = one(
        right_arm,
        r"value = JudgmentValue::Inferred\((shared_sort|query\.shared_type)\);",
    )
    require(
        right_arm,
        """value.require_checked();pending.push(Pending::ConversionScope{prefix:context.bindings.len(),});
        pending.push(Pending::Conversion(comparison::Work::SharedSort(query)));
        value=JudgmentValue::Inferred("""
        + saved
        + ");",
    )
    guard = one(t, r"Self::SharedSort\(query\) => (\{.*?^                    \})")
    guard = replace(guard, "let inferred = value.require_inferred();", "")
    anchor = "if sort.is_strict()"
    guard = replace(
        guard,
        anchor,
        """proof { assert(sorted(context,query,sort)); if sort is Strict { assert(strict_at(context,query)); } }
                        """
        + anchor,
    )
    if call == "CheckConversion":
        first = f"check(context,{left},{expected_l},sort,&mut events)?;" if left else ""
        second = (
            f"check(context,{right},{expected_r},sort,&mut events)?;" if right else ""
        )
    else:
        first = second = ""
    tags = {
        "SORT": one(term, r"^(pub enum Sort \{.*?^\})"),
        "IS_STRICT": one(term, r"pub fn is_strict\(&self\) -> bool (\{.*?^    \})"),
        "INFERRED_SORT": one(
            t, r"^fn inferred_sort\(.*?-> Result<Sort, CoreError> (\{.*?^\})"
        ),
        "HEAD": one(
            t,
            r"^        fn head\(.*?-> Result<TermHandle, CoreError> (\{.*?^        \})",
        ),
        "SHARED_SORT": guard,
        "INFER_TERM": typed_infer,
        "LEFT_CHECK": first,
        "RIGHT_CHECK": second,
        "SAVED_SORT": saved,
    }
    out = (HERE / "Entry.rs.in").read_text(encoding="utf-8")
    for name, text in tags.items():
        out = replace(out, "@@" + name + "@@", text)
    return out


def check(verus, compiler, out):
    version = subprocess.check_output([verus, "--version"], text=True)
    if "Version: " + VERUS not in (s.strip() for s in version.splitlines()):
        raise ValueError("unexpected Verus version")
    src = read(compiler)
    verify_case(verus, out, "typed_conversion", generate(src))
    left_check = """current = Operation::CheckFormed {
                            term: query.terms.left,
                            expected: query.shared_type,
                            sort: Some(sort),
                        };
                        break;"""
    right_check = left_check.replace("query.terms.left", "query.terms.right")
    controls = [
        (
            "internal_entry",
            "typing.rs",
            "drive(arena, context, Operation::CheckConversion(query), budget)",
            "drive(arena, context, Operation::Convert(query), budget)",
            "assertion failed",
        ),
        (
            "omit_left",
            "typing.rs",
            left_check,
            "value = JudgmentValue::Checked;",
            "assertion failed",
        ),
        (
            "omit_right",
            "typing.rs",
            right_check,
            "value = JudgmentValue::Checked;",
            "assertion failed",
        ),
        (
            "repeat_left",
            "typing.rs",
            right_check,
            right_check.replace("query.terms.right", "query.terms.left"),
            "assertion failed",
        ),
        (
            "wrong_operand_type",
            "typing.rs",
            right_check,
            right_check.replace(
                "expected: query.shared_type", "expected: query.terms.left"
            ),
            "precondition not satisfied",
        ),
        (
            "wrong_inferred_type",
            "typing.rs",
            "pending.push(Pending::ConversionType(query));\n                    current = Operation::Infer(query.shared_type);",
            "pending.push(Pending::ConversionType(query));\n                    current = Operation::Infer(query.terms.left);",
            "precondition not satisfied",
        ),
        (
            "wrong_saved_sort",
            "typing.rs",
            "value = JudgmentValue::Inferred(shared_sort);",
            "value = JudgmentValue::Inferred(query.shared_type);",
            "precondition not satisfied",
        ),
        (
            "relevant_irrelevance",
            "typing.rs",
            "if sort.is_strict()\n                            || arena.structurally_equal_dag",
            "if sort.is_strict() || true\n                            || arena.structurally_equal_dag",
            "postcondition not satisfied",
        ),
        (
            "wrong_sort_tag",
            "term.rs",
            "matches!(self, Sort::Strict(_))",
            "matches!(self, Sort::Type(_))",
            "postcondition not satisfied",
        ),
        (
            "compare_left_head_twice",
            "typing.rs",
            "if arena.structurally_equal_dag(left, right) {\n                                Step::Complete(true)",
            "if arena.structurally_equal_dag(left, left) {\n                                Step::Complete(true)",
            "postcondition not satisfied",
        ),
        (
            "wrong_head_retention",
            "typing.rs",
            "head(arena, context, query.terms.right, budget, query.retained)?;",
            "head(arena, context, query.terms.right, budget, 0)?;",
            "postcondition not satisfied",
        ),
    ]
    for label, file, before, after, diagnostic in controls:
        mutation = dict(src)
        mutation[file] = replace(src[file], before, after)
        verify_case(verus, out, label, generate(mutation), diagnostic)
    tests = [
        "public_conversion_forms_both_operands_before_reduction",
        "public_conversion_forms_both_strict_proofs_before_irrelevance",
        "public_conversion_checks_level_arity_before_reflexivity",
        "public_retaining_conversion_checks_operands_and_keeps_opaque_heads",
    ]
    for name in tests:
        p = subprocess.run(
            ["mbx", "test", "--locked", "-p", "mathematical-kernel", "--lib", name],
            cwd=compiler,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            check=False,
        )
        report = p.stdout + p.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if (
            p.returncode
            or f"::{name} ... ok" not in report
            or "1 passed; 0 failed" not in report
        ):
            raise RuntimeError(report)
    print(
        f"Typed conversion passed Verus, {len(controls)} source controls and {len(tests)} production tests. Evidence: {out}",
        flush=True,
    )


if __name__ == "__main__":
    exe = ROOT / "soundness/levels/target/verus-release/verus-x86-win/verus.exe"
    check(
        os.getenv("VERUS") or (str(exe) if exe.exists() else "verus"),
        ROOT / ".omega",
        ROOT / ".out/conversion-entry",
    )
