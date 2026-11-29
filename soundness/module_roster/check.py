"""Verify the slot roster, positional classification, and semantic proof batch."""

import argparse
import re
import subprocess
from pathlib import Path

from soundness.batch.check import reviewed
from soundness.batch_import.check import program as batch_program
from soundness.indexed_roots.check import BLOBS, RECEIVER
from soundness.levels.check_rust import replace_once
from soundness.module_roster.compiled import native_probe
from soundness.module_roster.source import project
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def program(compiler):
    if compiler.resolve() != (ROOT / ".omega").resolve():
        raise ValueError("the batch extractor uses the proof project's pinned checkout")
    blob = subprocess.check_output(
        ["git", "-C", compiler, "hash-object", "--", RECEIVER], text=True
    ).strip()
    if blob != BLOBS[RECEIVER]:
        raise ValueError("review the changed module receiver and helpers")
    marks = (ROOT / "soundness/indexed_roots/Roots.rs.in").read_text()
    marks = marks[marks.index("spec fn missing(") : marks.index("spec fn used(")]
    frame = project(
        (compiler / RECEIVER).read_text(), (HERE / "Roster.rs.in").read_text()
    ).replace("@@MARK_LEMMAS@@", marks)
    return batch_program(compiler, reviewed()) + "\n" + frame


def check(verus, compiler, out, omega=None):
    code = program(compiler)
    verify_case(verus, out, "module_roster", code)
    controls = [
        (
            "omit_requested_call",
            "match_calls",
            "if a.calls.len()!=e.calls.len()",
            "if false",
            "postcondition",
        ),
        (
            "repeated_call_key",
            "find_key",
            "if single.is_some(){return Err(());}",
            "",
            "invariant",
        ),
        (
            "reuse_call",
            "match_calls",
            "if used[k]{return Err(());}",
            "",
            "precondition",
        ),
        (
            "drop_trusted_arity",
            "positions",
            " || t.actuals.len()!=t.formals.len()",
            "",
            "precondition",
        ),
        (
            "wrong_actual_position",
            "classify",
            "let term=c.actuals[s.pos];",
            "let term=c.actuals[0];",
            "assertion failed",
        ),
        (
            "wrong_trusted_source",
            "classify",
            "grant_carrier(src,f.name,k)?",
            "grant_carrier(term,f.name,k)?",
            "assertion failed",
        ),
        (
            "grant_implication_key",
            "classify",
            "let g=permission(s,gk)?;",
            "let g=permission(s,k)?;",
            "assertion failed",
        ),
        (
            "wrong_full_signature",
            "grant_carrier",
            "bytes:intern_bytes(&b)?",
            "bytes:expected.bytes",
            "postcondition",
        ),
        (
            "lose_application_arguments",
            "classify",
            "if args!=sa || block!=sb",
            "if block!=sb",
            "assertion failed",
        ),
        (
            "wrong_argument_domain",
            "application",
            "check_operand(&d,domain,k)?;",
            "check_operand(&d,codomain,k)?;",
            "assertion failed",
        ),
        (
            "wrong_application_result",
            "application",
            "check_operand(&d,h,key)?;",
            "check_operand(&d,d.certificate.expected,key)?;",
            "assertion failed",
        ),
        (
            "unapproved_forward",
            "classify",
            "Ok(Outcome::Forwarded(permission(s,k)?))",
            "Ok(Outcome::Forwarded(BTreeSet::new()))",
            "postcondition",
        ),
        (
            "wrong_forward_scope",
            "forward",
            "if f.generic && (block || term!=src || !origin.generic)",
            "if f.generic && (!origin.generic)",
            "postcondition",
        ),
        (
            "ignore_nested_evidence",
            "classify",
            "if contains_math(a,c,term)",
            "if false",
            "postcondition",
        ),
        (
            "skip_queue_item",
            "row_queue",
            "if let Outcome::Proof(j)=&xs[i] {q.push(j);",
            "if let Outcome::Proof(j)=&xs[i] {",
            "assertion failed",
        ),
        (
            "skip_whole_batch",
            "finish_module",
            "batch(arena,budget,&inputs).map_err(|_|())?;",
            "",
            "assertion failed",
        ),
        (
            "omit_slot_grants",
            "finish_module",
            "check_grants(&j.decoded,&j.permission).map_err(|_|())?;",
            "",
            "invariant",
        ),
    ]
    for name, fun, before, after, diag in controls:
        path = out / (name + ".rs")
        path.write_text(replace_once(code, before, after), encoding="utf-8")
        result = subprocess.run(
            [
                verus,
                "--crate-type=lib",
                "--verify-root",
                "--verify-function",
                fun,
                path,
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if (
            result.returncode == 0
            or diag not in report
            or "rlimit) exceeded" in report
            or not re.search(
                r"^verification results:: \d+ verified, 1 errors \(partial verification",
                report,
                re.MULTILINE,
            )
        ):
            raise RuntimeError(f"expected {name} to fail in {fun}:\n{report}")
    if omega is None:
        import verify

        omega = verify.prepare_compiler()
    native_probe(omega, compiler, out / "production")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=ROOT / ".out/module-roster")
    parser.add_argument(
        "--omega", type=Path, help="already built binary from the pinned checkout"
    )
    args = parser.parse_args()
    check(args.verus, ROOT / ".omega", args.out, args.omega)
