"""Verify the source-bound single-actual receiver for the project's pinned Omega."""

import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
from soundness.verus_run import verify_case

WIRE = (
    "source-rust/subsystems/compiler/psi/artifact/wire/src/mathematical_proof_actual.rs"
)
KERNEL = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/"
BLOBS = {
    WIRE: "79d751ca78a37a56a53edfc10d7a3de078b02c19",
    KERNEL + "certificate.rs": "c87e097be133743b92571bdf87d2ecb0296716d6",
    KERNEL + "signature.rs": "3e79e7eb1e5c432b467c3dc456dc9bc4522cc1a1",
}
VERUS = "0.2026.11.22.1ce6a59"


def unique(s, pattern):
    matches = re.findall(pattern, s, re.DOTALL | re.MULTILINE)
    if len(matches) != 1:
        raise ValueError(f"nonunique source extraction: {pattern}")
    return matches[0]


def replace(s, old, new):
    if s.count(old) != 1:
        raise ValueError(f"expected one occurrence of {old!r}")
    return s.replace(old, new)


def reviewed(compiler):
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    rev = (ROOT / "omega-revision").read_text().strip()
    if git("rev-parse", "HEAD") != rev:
        raise ValueError("Omega checkout differs from pin")
    for path, blob in BLOBS.items():
        if (
            git("rev-parse", rev + ":" + path) != blob
            or git("hash-object", "--path", path, path) != blob
        ):
            raise ValueError(f"unexpected source at {path}")
    return {path: (compiler / path).read_text(encoding="utf-8") for path in BLOBS}


def annotated(src):
    raw = src[WIRE]

    def body(name):
        return unique(
            raw, r"^(?:pub )?fn " + name + r"\(.*?\) -> Result<[^\n]*> (\{.*?^\})"
        )

    prepare = body("prepare_mathematical_proof_actual")
    # Convert heterogeneous string comparison to the equivalent borrowed-str
    # comparison for which vstd supplies contracts.
    prepare = replace(
        prepare,
        "type_identity != expected_source_identity",
        "type_identity.as_str() != expected_source_identity",
    )
    test = unique(
        prepare,
        r"(mathematical_carrier_key\(&decoded\.arena, &decoded\.certificate\)\s*\.map_err\(MathematicalProofActualError::Wire\)\?)\s*!= expected_carrier_key",
    )
    prepare = re.sub(
        re.escape(test) + r"\s*!= expected_carrier_key",
        lambda _: "diff_key(&(" + test + "), expected_carrier_key)",
        prepare,
        count=1,
    )
    grant = body("check_grants")
    set_expr = unique(
        grant,
        r"(closure\s*\.difference\(granted_assumptions\)\s*\.copied\(\)\s*\.collect::<BTreeSet<_>>\(\))",
    )
    grant = replace(grant, set_expr, "difference(&closure, granted_assumptions)")
    grant = replace(
        grant,
        "    Ok(())",
        """    proof {
        assert(ungranted@ =~= Set::empty());
        assert forall|i:u32| #[trigger] closure@.contains(i) implies granted_assumptions@.contains(i) by {
            if !granted_assumptions@.contains(i) { assert(ungranted@.contains(i)); }
        }
    }
    Ok(())""",
    )
    rawsig = src[KERNEL + "signature.rs"]
    tags = {
        "KIND": unique(rawsig, r"^(pub enum DeclarationKind \{.*?^\})").replace(
            "#[default]", ""
        ),
        "DECLARATION": unique(rawsig, r"^(pub struct Declaration \{.*?^\})"),
        "CERTIFICATE": unique(
            src[KERNEL + "certificate.rs"],
            r"^(pub struct MathematicalCertificate \{.*?^\})",
        ),
        "PREPARE_BODY": prepare,
        "VERIFY_BODY": body("verify_mathematical_proof_actual"),
        "GRANTS_BODY": grant,
        "KEY_BODY": body("mathematical_carrier_key"),
    }
    out = (HERE / "Receiver.rs.in").read_text(encoding="utf-8")
    for name, text in tags.items():
        out = replace(out, "@@" + name + "@@", text)
    return re.sub(
        r"\.map_err\(MathematicalProofActualError::(Wire|Kernel)\)",
        lambda m: ".map_err(|e| MathematicalProofActualError::" + m[1] + "(e))",
        out,
    )


def check(verus, compiler, out):
    version = subprocess.check_output([verus, "--version"], text=True)
    if "Version: " + VERUS not in (s.strip() for s in version.splitlines()):
        raise ValueError("unexpected Verus version")
    sources = reviewed(compiler)
    original = sources[WIRE]
    frames = [
        (
            "missing_source",
            "prepare_mathematical_proof_actual",
            "if type_identity != expected_source_identity",
            "if false && type_identity != expected_source_identity",
            "postcondition not satisfied",
        ),
        (
            "missing_local_context",
            "prepare_mathematical_proof_actual",
            "if !decoded.certificate.context.is_empty()",
            "if false && !decoded.certificate.context.is_empty()",
            "postcondition not satisfied",
        ),
        (
            "missing_level_check",
            "prepare_mathematical_proof_actual",
            "|| decoded.certificate.level_arity != 0",
            "|| false && decoded.certificate.level_arity != 0",
            "postcondition not satisfied",
        ),
        (
            "missing_caller_key",
            "prepare_mathematical_proof_actual",
            "if mathematical_carrier_key(",
            "if false && mathematical_carrier_key(",
            "postcondition not satisfied",
        ),
        (
            "wrong_argument_bytes",
            "prepare_mathematical_proof_actual",
            "decode_mathematical_certificate(certificate)",
            "decode_mathematical_certificate(&Vec::new())",
            "postcondition not satisfied",
        ),
        (
            "accept_other_variant",
            "prepare_mathematical_proof_actual",
            "return Err(MathematicalProofActualError::NotMathematical);",
            "return decode_mathematical_certificate(&Vec::new()).map_err(MathematicalProofActualError::Wire);",
            "postcondition not satisfied",
        ),
        (
            "key_omits_signature",
            "mathematical_carrier_key",
            "term: certificate.expected,",
            "signature: Vec::new(), term: certificate.expected,",
            "postcondition not satisfied",
        ),
        (
            "retain_proof_in_key",
            "mathematical_carrier_key",
            "term: certificate.expected,",
            "term: certificate.term,",
            "postcondition not satisfied",
        ),
        (
            "omit_kernel",
            "verify_mathematical_proof_actual",
            "verify_mathematical_certificate(&mut decoded.arena, &decoded.certificate, budget)\n        .map_err(MathematicalProofActualError::Kernel)?;",
            "",
            "postcondition not satisfied",
        ),
        (
            "omit_grants",
            "verify_mathematical_proof_actual",
            "check_grants(&decoded, granted_assumptions)",
            "Ok(())",
            "postcondition not satisfied",
        ),
        (
            "allow_missing_grants",
            "check_grants",
            "if !ungranted.is_empty()",
            "if false && !ungranted.is_empty()",
            "assertion failed",
        ),
    ]
    verify_case(verus, out, "receiver", annotated(sources))
    print("Receiver verified.", flush=True)
    for name, function, old, new, diagnostic in frames:
        frame = unique(
            original,
            r"^((?:pub )?fn " + function + r"\(.*?\) -> Result<[^\n]*> \{.*?^\})",
        )
        changed = dict(sources)
        changed[WIRE] = replace(original, frame, replace(frame, old, new))
        verify_case(verus, out, name, annotated(changed), diagnostic)
    test = "theorem_type_identity_and_assumption_grants_use_their_own_signatures"
    result = subprocess.run(
        ["mbx", "test", "--locked", "-p", "terminal-wire", "--lib", test],
        cwd=compiler,
        check=False,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
    )
    report = result.stdout + result.stderr
    (out / "production_receiver.log").write_text(report, encoding="utf-8")
    if (
        result.returncode
        or "1 passed; 0 failed" not in report
        or f"::{test} ... ok" not in report
    ):
        raise RuntimeError(report)
    print(
        f"Receiver verified {len(frames)} omission or substitution controls and the production signature/grant test. Evidence: {out}",
        flush=True,
    )


if __name__ == "__main__":
    fallback = ROOT / "soundness/levels/target/verus-release/verus-x86-win/verus.exe"
    check(
        os.getenv("VERUS") or (str(fallback) if fallback.exists() else "verus"),
        ROOT / ".omega",
        ROOT / ".out/receiver-proof-dev",
    )
