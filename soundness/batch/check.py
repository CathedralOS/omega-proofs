"""Verify the source-bound batch frame at the proof project's Omega revision."""

import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
KERNEL = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/"
BLOBS = {
    KERNEL + "certificate.rs": "c87e097be133743b92571bdf87d2ecb0296716d6",
    KERNEL + "signature.rs": "3e79e7eb1e5c432b467c3dc456dc9bc4522cc1a1",
}
BLOBS[KERNEL + "typing.rs"] = "99ef6a0c808e3b5e069b835c683835b50e700ef7"
BLOBS["source-rust/foundation/arena/src/arena.rs"] = (
    "a165454b5fa3f405799fc521a409fb2db5f2a99d"
)
VERUS = "0.2026.11.22.1ce6a59"


def unique(s, pattern):
    hits = re.findall(pattern, s, re.DOTALL | re.MULTILINE)
    if len(hits) != 1:
        raise ValueError(f"expected one match for {pattern}, found {len(hits)}")
    return hits[0]


def reviewed(compiler=None):
    root = compiler if compiler is not None else ROOT / ".omega"

    def git(*args):
        return subprocess.check_output(["git", "-C", root, *args], text=True).strip()

    rev = (ROOT / "omega-revision").read_text().strip()
    if git("rev-parse", "HEAD") != rev:
        raise ValueError("checkout differs from Omega pin")
    sources = {}
    for path, blob in BLOBS.items():
        if (
            git("rev-parse", rev + ":" + path) != blob
            or git("hash-object", "--path", path, path) != blob
        ):
            raise ValueError(f"unexpected batch dependency: {path}")
        sources[Path(path).name] = (root / path).read_text(encoding="utf-8")
    return sources


def generate(src):
    from soundness.inference_cache.check import certificate_driver

    certificate_driver(src["typing.rs"])
    raw = src["certificate.rs"]
    source = unique(
        raw,
        r"pub fn verify_mathematical_certificates\(.*?\) -> Result<\(\), MathematicalCertificateBatchError> \{(.*?)^    \}",
    )
    # Each accepted operation belongs to this one frame. Iterator/closure/? control
    # is lowered to checked explicit loops and error branches in Frame.rs.in.
    pattern = """let mut destination = TermArena::new();
    let mut imported = ImportedTerms::new(&mut destination);
    let mut signatures: Vec<(Vec<Declaration>, Signature)> = Vec::new();
    for (ordinal, (source, certificate)) in ITER {
        let certificate = imported.certificate(source, certificate)
            .map_err(|error| MathematicalCertificateBatchError { IMPORTORD, error })?;
        let result = (|| {
            let signature = if let Some((_, signature)) = LOOK.find(|(declarations, _)| TEST)
            { signature.clone() } else {
                let signature = check_signature(imported.arena, &certificate.signature, budget)?;
                signatures.push((PUSH, signature.clone())); signature
            };
            crate::typing::check_certificate_context(imported.arena,
                Context::with_level_arity(ARITY).with_signature(signature),
                BIND, TERM, EXPECT, budget,)
        })();
        result.map_err(|error| MathematicalCertificateBatchError { JUDGORD, error })?;
    }
    Ok(())"""
    stripped = lambda s: re.sub(r"\s+", "", s)
    options = {
        "LOOK": ["signatures.iter()", "signatures.iter().take(0)"],
        "ITER": [
            "certificates.iter().enumerate()",
            "certificates.iter().take(0).enumerate()",
        ],
        "TEST": [
            "*declarations == certificate.signature",
            "declarations.len() == certificate.signature.len()",
        ],
        "PUSH": ["certificate.signature.clone()", "Vec::new()"],
        "ARITY": ["certificate.level_arity", "0"],
        "BIND": ["&certificate.context", "&[]"],
        "TERM": ["certificate.term", "certificate.expected"],
        "EXPECT": ["certificate.expected", "certificate.term"],
        "IMPORTORD": ["ordinal", "ordinal:0"],
        "JUDGORD": ["ordinal", "ordinal:0"],
    }
    regex = re.escape(stripped(pattern))
    for marker, choices in options.items():
        regex = regex.replace(
            marker,
            "(?P<"
            + marker
            + ">"
            + "|".join(re.escape(stripped(x)) for x in choices)
            + ")",
        )
    m = re.fullmatch(regex, stripped(source))
    if not m:
        raise ValueError("unrecognized production batch frame")
    val = {
        name: next(x for x in choices if stripped(x) == m[name])
        for name, choices in options.items()
    }
    decls = src["signature.rs"]
    tags = {
        "KIND": unique(decls, r"^pub enum (DeclarationKind \{.*?^\})").replace(
            "#[default]", ""
        ),
        "DECL": unique(decls, r"^pub struct (Declaration \{.*?^\})"),
        "CACHE_TEST": val["TEST"],
        "CACHE_PUSH_KEY": val["PUSH"],
        "ARITY": val["ARITY"],
        "LOOKUP": "i<signatures.len()" if ".take(0)" not in val["LOOK"] else "false",
        "BINDINGS": val["BIND"],
        "TERM": val["TERM"],
        "EXPECTED": val["EXPECT"],
        "CONTINUE": "ordinal<certificates.len()"
        if ".take(0)" not in val["ITER"]
        else "false",
    }
    typing = src["typing.rs"]
    certificate_driver(typing)
    for tag, method in (
        ("CONTEXT_INIT", "with_level_arity"),
        ("CONTEXT_SIGNATURE", "with_signature"),
    ):
        tags[tag] = unique(
            typing,
            r"^    pub fn " + method + r"\([^\n]*\) -> (?:Context|Self) (\{.*?^    \})",
        )
    tags["HANDLE_EQ"] = unique(
        src["arena.rs"],
        r"impl<T> PartialEq for Handle<T> \{\s*#\[inline\]\s*fn eq\(&self, other: &Self\) -> bool (\{.*?^    \})",
    )
    tags["IMPORT_ORDINAL"] = "ordinal" if val["IMPORTORD"] == "ordinal" else "0"
    tags["JUDGMENT_ORDINAL"] = "ordinal" if val["JUDGORD"] == "ordinal" else "0"
    tags["KIND"] = "enum " + tags["KIND"]
    tags["DECL"] = "struct " + tags["DECL"]
    code = (HERE / "Frame.rs.in").read_text(encoding="utf-8")
    for tag, text in tags.items():
        if code.count("@@" + tag + "@@") != 1:
            raise ValueError(f"bad template field {tag}")
        code = code.replace("@@" + tag + "@@", text)
    return code


def run_verus(verus, out, label, code, negative=False):
    path = out / (label + ".rs")
    path.write_text(code, encoding="utf-8")
    p = subprocess.run(
        [verus, "--crate-type=lib", path], capture_output=True, text=True, check=False
    )
    report = p.stdout + p.stderr
    (out / (label + ".log")).write_text(report, encoding="utf-8")
    lines = [
        line
        for line in p.stdout.splitlines()
        if line.startswith("verification results::")
    ]
    if not negative:
        if p.returncode or lines != ["verification results:: 14 verified, 0 errors"]:
            raise RuntimeError(report)
    elif (
        p.returncode == 0
        or not lines
        or not re.fullmatch(
            r"verification results:: 13 verified, 1 errors",
            lines[0],
        )
    ):
        raise RuntimeError(
            f"mutation {label} must reach and fail verification:\n{report}"
        )
    refusals = {
        "same_length_cache_hit": "assert(yes == (declarations@ =~= certificate.signature@))",
        "always_miss_cache": "assert(!cached(signatures@,certificate.signature@))",
        "wrong_cache_key": "signatures@[j]).0@==signatures@[j].1.key@",
        "drop_context": "r is Ok ==> checked(moved(source,input))",
        "wrong_expected": "r is Ok ==> checked(moved(source,input))",
        "wrong_witness": "r is Ok ==> checked(moved(source,input))",
        "wrong_import_blame": "Err(Failure::Import)=>return Err(Rejection{ordinal:0",
        "zero_arity": "r is Ok ==> checked(moved(source,input))",
        "skip_batch": "at the end of the function body",
        "wrong_blame": "Err(Failure::Judgment)=>return Err(Rejection{ordinal:0",
    }
    if negative and refusals[label] not in report:
        raise RuntimeError(f"wrong obligation failed for {label}:\n{report}")
    print(label, lines[0], flush=True)


def check(verus, out, compiler=None):
    compiler = compiler or ROOT / ".omega"
    version = subprocess.check_output([verus, "--version"], text=True)
    if "Version: " + VERUS not in (s.strip() for s in version.splitlines()):
        raise ValueError("unexpected Verus version")
    out.mkdir(parents=True, exist_ok=True)
    sources = reviewed(compiler)
    run_verus(verus, out, "batch", generate(sources))
    mutations = [
        (
            "same_length_cache_hit",
            "*declarations == certificate.signature",
            "declarations.len() == certificate.signature.len()",
        ),
        (
            "always_miss_cache",
            "signatures\n                    .iter()\n                    .find",
            "signatures.iter().take(0).find",
        ),
        (
            "wrong_cache_key",
            "signatures.push((certificate.signature.clone(),",
            "signatures.push((Vec::new(),",
        ),
        (
            "drop_context",
            "&certificate.context,",
            "&[],",
        ),
        (
            "wrong_expected",
            "certificate.expected,\n                    budget,",
            "certificate.term,\n                    budget,",
        ),
        (
            "wrong_witness",
            "certificate.term,\n                    certificate.expected,",
            "certificate.expected,\n                    certificate.expected,",
        ),
        (
            "wrong_import_blame",
            ".certificate(source, certificate)\n                .map_err(|error| MathematicalCertificateBatchError { ordinal, error })",
            ".certificate(source, certificate)\n                .map_err(|error| MathematicalCertificateBatchError { ordinal: 0, error })",
        ),
        (
            "zero_arity",
            "Context::with_level_arity(certificate.level_arity)",
            "Context::with_level_arity(0)",
        ),
        (
            "skip_batch",
            "certificates.iter().enumerate()",
            "certificates.iter().take(0).enumerate()",
        ),
        (
            "wrong_blame",
            "result.map_err(|error| MathematicalCertificateBatchError { ordinal, error })",
            "result.map_err(|error| MathematicalCertificateBatchError { ordinal: 0, error })",
        ),
    ]
    source = sources["certificate.rs"]
    # Move just the batch function into the mutation window. Other functions in
    # the same blob legitimately use the same source expressions.
    start = source.index("    pub fn verify_mathematical_certificates(")
    end = source.index("    pub(super) fn share_certificate_in_place", start)
    frame = source[start:end]
    for label, original, changed in mutations:
        if frame.count(original) != 1:
            raise ValueError(f"bad mutation window for {label}")
        negative = dict(sources)
        negative["certificate.rs"] = (
            source[:start] + frame.replace(original, changed) + source[end:]
        )
        run_verus(verus, out, label, generate(negative), negative=True)
    tests = [
        "batch_shares_exact_signature_across_distinct_arenas_and_checks_each_judgment",
        "batch_rechecks_changed_signature_body_and_context_formation",
    ]
    for name in tests:
        p = subprocess.run(
            ["mbx", "test", "--locked", "-p", "mathematical-kernel", "--lib", name],
            cwd=compiler,
            check=False,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        )
        report = p.stdout + p.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if (
            p.returncode
            or "1 passed; 0 failed" not in report
            or f"::{name} ... ok" not in report
        ):
            raise RuntimeError(report)
    print("The two production batch tests passed.", flush=True)


if __name__ == "__main__":
    if not __package__:
        sys.path.insert(0, str(ROOT))
    fallback = ROOT / "soundness/levels/target/verus-release/verus-x86-win/verus.exe"
    check(
        os.environ.get("VERUS") or (str(fallback) if fallback.exists() else "verus"),
        ROOT / ".out/batch-frame",
    )
