"""Trace production source acceptance, portable citation and exact-source replay."""

import json
import os
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
import verify

SOURCE = "source-rust/subsystems/compiler/source-to-psi/"
PIPE = SOURCE + "pipeline/"
PARSE = PIPE + "01_tokens-to-syntax-trees/src/"
RESOLVE = PIPE + "02_syntax-trees-to-symbol-resolved-trees/src/"
TYPED = PIPE + "03_symbol-resolved-trees-to-typed-trees/src/"
LOWER = PIPE + "05_prepared-typed-trees-to-lowered-program/src/"
CHECK = PIPE + "06_lowered-program-to-checked-program/src/"
PSI = "source-rust/subsystems/compiler/psi/"
POINTS = [
    (
        "judge before publication",
        SOURCE + "driver.rs",
        "product.judge(continuation, entry, accounting, timings)",
    ),
    (
        "publish checked source",
        SOURCE + "driver.rs",
        "product.publish(&checked, timings)",
    ),
    (
        "parse",
        PARSE + "contracts/clauses.rs",
        'let kind = if input.at_contextual("requires")',
    ),
    (
        "resolve",
        RESOLVE + "lowering/state.rs",
        "CapabilityContractKind::Requires => (SignatureContractKind::Requires, None),",
    ),
    (
        "type facts",
        TYPED + "declarations/contracts_and_signatures.rs",
        "lower_proof_facts(lowerer, contract.facts)",
    ),
    (
        "named theorem argument",
        LOWER + "read/theorems.rs",
        "pub(super) fn theorem_source(",
    ),
    (
        "machine premise",
        LOWER + "read/machine.rs",
        "self.contract_clause(id, &required, fact, true)",
    ),
    (
        "machine conclusion",
        LOWER + "read/machine.rs",
        "self.contract_clause(id, &exit, fact, false)?",
    ),
    (
        "empty clause handling",
        LOWER + "read/contracts.rs",
        "if self.states_nothing(id, expression, requirement)?",
    ),
    (
        "scalar equality",
        LOWER + "read/contracts.rs",
        "BinaryOperator::Equal => canonical::equal(left, right, id),",
    ),
    (
        "abstract alias",
        LOWER + "read/theorems.rs",
        "data_subjects::flatten(&sources, &signature.requires, &signature.ensures)",
    ),
    (
        "alias expected type",
        LOWER + "read/theorems.rs",
        "let expected = terminal_semantics::theorems::contract_type(",
    ),
    (
        "guarantee at exit",
        CHECK + "obligations/minted.rs",
        "fn returns(&mut self, lowered: &TerminalMachine, block: BlockId, exit: EdgeId)",
    ),
    (
        "citation synthesis",
        CHECK + "proofs/theorems.rs",
        "pub(crate) fn finalize_citations(",
    ),
    (
        "citation proof roster",
        PSI + "semantics/src/theorems.rs",
        "implication(aliases, implication(ensures, expected)),",
    ),
    (
        "individual obligation",
        CHECK + "lib.rs",
        "pub(crate) fn derive_theorem_obligation(",
    ),
    (
        "construct mathematical term",
        PSI + "semantics/src/theorems.rs",
        "pub fn denote_citation(",
    ),
    (
        "closed theorem",
        PSI + "semantics/proofs/bounded/bounded_denotation/theorems.rs",
        "pub fn verify_bounded_theorem(",
    ),
    (
        "recheck abstracted certificate",
        PSI + "semantics/proofs/mathematical/certificate_abstraction.rs",
        "verify_mathematical_certificate(rewrite.arena, &certificate, rewrite.budget)?;",
    ),
    (
        "kernel judgment",
        PSI + "semantics/proofs/mathematical/certificate.rs",
        "pub fn verify_mathematical_certificate(",
    ),
    (
        "actual and carrier",
        PSI + "artifact/wire/src/theorem_citations.rs",
        "pub fn theorem_citation_actual(",
    ),
    (
        "verify carried proofs",
        PSI + "artifact/wire/src/theorem_citations.rs",
        "pub fn validate_theorem_evidence(",
    ),
    (
        "publish checked Psi",
        PIPE + "07_checked-program-to-psi/src/source/publication.rs",
        "let produced = self.accepted()?.produce(Default::default(), timings)?;",
    ),
    (
        "erased data laws",
        LOWER + "read/signature.rs",
        "fn read_laws(&mut self, id: MachineId)",
    ),
    ("inductive proof", CHECK + "proofs/laws.rs", "fn prove_law("),
    (
        "kernel checks inductive statement",
        CHECK + "proofs/laws.rs",
        "MathematicalCertificate::with_signature(prefix, Vec::new(), proof, statement);",
    ),
    (
        "bodyless boundary claim",
        RESOLVE + "lowering/machine.rs",
        "} else if machine.bodyless && machine.boundary {",
    ),
]


def trace_sources(compiler, pin, out):
    results = []
    for role, path, anchor in POINTS:
        expected = verify.run(
            ["git", "rev-parse", pin + ":" + path], cwd=compiler
        ).strip()
        if (
            verify.run(
                ["git", "hash-object", "--path", path, path], cwd=compiler
            ).strip()
            != expected
        ):
            raise ValueError(f"Changed working copy of {path}")
        source = (compiler / path).read_text(encoding="utf-8").splitlines()
        lines = [n for n, line in enumerate(source, 1) if anchor in line]
        if len(lines) != 1:
            raise ValueError(
                f"Expected one location of {anchor!r} for {role}, found {lines}"
            )
        results.append(
            {
                "stage": role,
                "path": path,
                "line": lines[0],
                "anchor": anchor,
                "blob": expected,
            }
        )
    (out / "source-locations.json").write_text(
        json.dumps({"revision": pin, "locations": results}, indent=2) + "\n",
        encoding="utf-8",
    )


def replace_one(s, before, after):
    if s.count(before) != 1:
        raise ValueError(f"Expected one occurrence of {before!r}")
    return s.replace(before, after)


def check(compiler, out):
    compiler, out = Path(compiler).resolve(), Path(out).resolve()
    pin = (ROOT / "omega-revision").read_text().strip()
    if (
        compiler != verify.COMPILER.resolve()
        or verify.run(["git", "rev-parse", "HEAD"], cwd=compiler).strip() != pin
    ):
        raise ValueError("The source trace requires the pinned proof-port compiler.")
    source_dir = ROOT / "proofs/Eq.trans.Bool"
    law = (source_dir / "law.omg").read_text(encoding="utf-8")
    main = (source_dir / "main.omg").read_text(encoding="utf-8")
    omega = verify.prepare_compiler()
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(compiler / "source/library"))
    out.mkdir(parents=True, exist_ok=True)
    trace_sources(compiler, pin, out)
    reports = []

    def invoke(directory, name, args, expected, needle=None, cwd=None):
        p = subprocess.run(
            args,
            cwd=cwd or directory,
            stdin=subprocess.DEVNULL,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        (directory / (name + ".log")).write_text(p.stdout, encoding="utf-8")
        if p.returncode != expected or (needle and needle not in p.stdout):
            raise RuntimeError(
                f"{directory.name}/{name}: got {p.returncode}, expected {expected} and {needle!r}\n{p.stdout}"
            )
        reports.append({"case": directory.name, "step": name, "exit": p.returncode})

    def case(
        name,
        law_text,
        main_text,
        *,
        emit_error=None,
        replay_error=None,
        source_error=None,
    ):
        directory = out / name
        directory.mkdir()
        (directory / "main.omg").write_text(main_text, encoding="utf-8")
        (directory / "law.omg").write_text(law_text, encoding="utf-8")
        invoke(
            directory,
            "check-law",
            ["mbx", "exec", omega, "--check", "law.omg"],
            2 if source_error else 0,
            source_error,
        )
        artifact = directory / "program.psi"
        invoke(
            directory,
            "emit",
            ["mbx", "exec", omega, "--emit-psi", artifact, "main.omg"],
            2 if emit_error else 0,
            emit_error,
        )
        if emit_error:
            if artifact.exists():
                raise AssertionError("Refused source published a Psi artifact")
            return
        if not artifact.is_file():
            raise AssertionError("Accepted source produced no Psi artifact")
        invoke(
            directory,
            "replay",
            [
                "mbx",
                "run",
                "--locked",
                "--manifest-path",
                ROOT / "receiver/Cargo.toml",
                "--",
                "Eq.trans.Bool",
                artifact,
            ],
            1 if replay_error else 0,
            replay_error
            or "saved proof accepted with no axioms; same proof refused for the disequality goal (type mismatch)",
            cwd=compiler,
        )
        reports[-1]["artifact_sha256"] = sha256(artifact.read_bytes()).hexdigest()

    case("authored", law, main)
    weak = replace_one(law, "ensures x == z", "ensures x == y")
    case(
        "weaker-named-source",
        weak,
        main,
        replay_error="the cited source theorem has different inputs, premises or conclusion",
    )
    case(
        "renamed-source",
        replace_one(law, "machine eq_trans(", "machine same_rule("),
        main.replace("::eq_trans>", "::same_rule>"),
    )
    removed = replace_one(law, "requires y == z\n", "")
    missing = "cannot prove ensures contract for exit from eq_trans"
    case(
        "missing-premise",
        removed,
        main,
        emit_error="explicit proof argument does not establish the complete aliased contract",
        source_error=missing,
    )
    case(
        "ordinary-call",
        law,
        """use law.omg as law;
machine main() {
    |law|::eq_trans(false, false, false);
    |law|::eq_trans(true, true, true);
}
""",
        replay_error="the saved program carries no named theorem citation",
    )
    nat = (ROOT / "proofs/Nat.add_comm/law.omg").read_text(encoding="utf-8")
    for name, authored, code, needle in [
        ("induction", nat, 0, None),
        (
            "induction-without-recursive-call",
            replace_one(nat, "add_comm(a, prev);", ""),
            1,
            "cannot prove ensures contract for `add_comm` in the case `Nat::Succ`",
        ),
    ]:
        directory = out / name
        directory.mkdir()
        (directory / "law.omg").write_text(authored, encoding="utf-8")
        invoke(
            directory,
            "check-law",
            ["mbx", "exec", omega, "--check", "law.omg"],
            code,
            needle,
        )
    (out / "observations.json").write_text(
        json.dumps({"omega_revision": pin, "runs": reports}, indent=2) + "\n",
        encoding="utf-8",
    )
    print(
        f"Compiler source trace passed {len(reports)} decisions on seven programs. Evidence: {out}",
        flush=True,
    )


if __name__ == "__main__":
    base = ROOT / ".out"
    base.mkdir(exist_ok=True)
    check(ROOT / ".omega", Path(tempfile.mkdtemp(prefix="compiler-source-", dir=base)))
