"""Verify selected unchanged Rust expressions from the pinned Omega universe implementation."""

import argparse
import re
import subprocess
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/term.rs"
SOURCE_BLOB = "7e6eba1ae313e134feae22aefa0662d68a3526f0"
VERUS = "0.2026.11.22.1ce6a59"


def unique_match(source, pattern):
    matches = re.findall(pattern, source, re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise ValueError(f"expected one Rust source match, found {len(matches)}: {pattern}")
    return matches[0]


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"expected exactly one occurrence of {old!r}")
    return source.replace(old, new)


def reviewed_source(compiler):
    def git(*args):
        return subprocess.check_output(["git", "-C", compiler, *args], encoding="utf-8").strip()

    revision = (ROOT / "omega-revision").read_text().strip()
    if git("rev-parse", "HEAD") != revision or git("rev-parse", f"{revision}:{SOURCE}") != SOURCE_BLOB:
        raise ValueError("the compiler checkout or the reviewed universe source blob changed")
    if git("hash-object", "--path", SOURCE, SOURCE) != SOURCE_BLOB:
        raise ValueError("the working implementation differs from the reviewed Rust blob")
    return (compiler / SOURCE).read_text(encoding="utf-8")


def extract(compiler):
    source = reviewed_source(compiler)
    normalizer = unique_match(source, r"    fn normal_form\(root: &Level\) -> NormalLevel (\{.*?^    \})")
    maximum = unique_match(source, r"pub fn maximum\(self, other: Level\) -> Level (\{.*?^        \})")
    expressions = {
        "LEVEL": unique_match(source, r"^(pub enum Level \{.*?^\})"),
        "NORMAL_LEVEL": unique_match(source, r"^    (struct NormalLevel \{.*?^    \})"),
        "MAXIMUM_BODY": maximum,
        "CHECKED_SUCCESSOR": unique_match(source, r"Level::Constant\(value\) => (value\.checked_add\(1\))\.map\(Level::Constant\)"),
        "CONSTANT_UPDATE": unique_match(normalizer, r"Level::Constant\(value\) => \{\s*([^\n]+)"),
        "PARAMETER_FLOOR": unique_match(normalizer, r"Level::Parameter\(index\) => \{\s*([^\n]+)"),
        "MERGE_OFFSET": unique_match(normalizer, r"\.and_modify\(\|old\| ([^\n]+)\)"),
        "DOMINANCE_TEST": unique_match(normalizer, r"\.is_some_and\(\|offset\| ([^\n]+)\)"),
        "CLEAR_FLOOR": unique_match(normalizer, r"\.is_some_and\([^\n]+\n\s*\{\s*([^\n]+)"),
        "SUCCESSOR_ADVANCE": unique_match(normalizer, r"Level::Successor\(inner\) => \{\s*([^\n]+)"),
        "MAXIMUM_ADVANCE": unique_match(normalizer, r"Level::Maximum\(left, right\) => \{\s*(pending\.[^\n]+\n\s*current = [^\n]+)"),
    }
    template = (HERE / "obligations.rs.in").read_text(encoding="utf-8")
    for key, expression in expressions.items():
        template = replace_once(template, "@@" + key + "@@", expression)
    if "@@" in template:
        raise ValueError("a template placeholder remains")
    return template


def check(verus, out):
    version = subprocess.check_output([verus, "--version"], encoding="utf-8")
    if f"Version: {VERUS}" not in (line.strip() for line in version.splitlines()):
        raise ValueError(f"expected Verus {VERUS}, got {version}")
    source = extract(ROOT / ".omega")
    out.mkdir(parents=True, exist_ok=True)

    def run(name, code, expected_error=None):
        file = out / (name + ".rs")
        file.write_text(code, encoding="utf-8")
        p = subprocess.run([verus, "--crate-type=lib", file], capture_output=True, text=True)
        report = p.stdout + p.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if expected_error is None:
            if p.returncode or "verification results:: 9 verified, 0 errors" not in report.splitlines():
                raise RuntimeError(report)
        elif (p.returncode == 0 or expected_error not in report
              or "verification results:: 8 verified, 1 errors" not in report.splitlines()):
            raise RuntimeError(f"expected {name} to be refused for {expected_error!r}:\n{report}")
        print(name, next((line for line in report.splitlines() if line.startswith("verification results::")), ""), flush=True)

    run("universe_rust", source)
    run("unbounded_constant_sum", replace_once(source, "requires *value as int + offset as int <= u64::MAX as int,", ""),
        "possible arithmetic underflow/overflow")
    run("unbounded_successor", replace_once(source, "requires offset < u64::MAX,", ""),
        "possible arithmetic underflow/overflow")
    run("wrong_closed_maximum", replace_once(source, "left.max(right)", "left.min(right)"),
        "postcondition not satisfied")
    run("wrong_dominance", replace_once(source, "*offset >= form.constant", "*offset <= form.constant"),
        "postcondition not satisfied")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus", help=f"Verus executable, version {VERUS}")
    parser.add_argument("--out", type=Path, default=HERE / "target" / "verus-proof")
    args = parser.parse_args()
    check(args.verus, args.out)
