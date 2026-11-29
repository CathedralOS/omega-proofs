"""Project the public indexed receiver and compose it with the verified batch."""

import argparse
import re
import subprocess
from pathlib import Path

from soundness.batch.check import reviewed
from soundness.batch_import.check import program as batch_program
from soundness.levels.check_rust import replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
DIR = "source-rust/subsystems/compiler/psi/"
RECEIVER = DIR + "artifact/wire/src/mathematical_proof_actual.rs"
BLOBS = {
    RECEIVER: "79d751ca78a37a56a53edfc10d7a3de078b02c19",
    DIR + "identities/declarations.rs": "fb3155b62833c432150f48922c4c47942c8cd168",
    DIR + "proofs/theorems.rs": "b27bf76f3ee51d33d7745d7af73d65529f7fbdb7",
}


def source_projection(compiler):
    for path, blob in BLOBS.items():
        working = subprocess.check_output(
            ["git", "-C", compiler, "hash-object", "--", path], text=True
        ).strip()
        if working != blob:
            raise ValueError(f"review changed {path} (found {working})")
    text = (compiler / RECEIVER).read_text()
    signature = "    pub fn verify_indexed_theorem_roots("
    if text.count(signature) != 1:
        raise ValueError("review indexed receiver declaration")
    body = (
        text.split(signature)[1]
        .split(") -> Result<(), Error> {", 1)[1]
        .split("\n    }\n", 1)[0]
    )
    # Consume the whole body in order. Reject every unprojected executable token.
    body = re.sub(r"\s+", "", body)
    tags = {}

    def take(rust, tag=None, projected=None):
        nonlocal body
        compact = re.sub(r"\s+", "", rust)
        if not body.startswith(compact):
            raise ValueError(f"expected {rust}, found {body[:130]}")
        body = body[len(compact) :]
        if tag:
            tags[tag] = projected

    def guard(expr, error, tag, translation):
        take(
            f"if {expr} {{return Err(Error::{error});}}",
            tag,
            f"if {translation} {{return Err(());}}",
        )

    guard(
        "module.proofs.indexed_theorems.len()!=expected.proofs.indexed_theorems.len()",
        "KernelCarrierMismatch",
        "LENGTH",
        "m.rows.len()!=e.rows.len()",
    )
    take(
        "let mut matched=vec![false;expected.proofs.indexed_theorems.len()];let mut pending=Vec::new();for actual in &module.proofs.indexed_theorems {if"
    )
    take(
        "actual.evidence_source_position as usize>=actual.source_contract.parameter_types.len()"
    )
    invalid = [
        "actual.evidence_source_position as usize>=actual.source_contract.parameter_count"
    ]
    for field in [
        "type_identity",
        "source_contract.semantic_declaration",
        "source_contract.callable",
    ]:
        take(f"||module.identities.text(actual.{field}).is_none_or(str::is_empty)")
        invalid.append(f"!name_present(m.identities,actual.{field})")
    tags["INVALID"] = " || ".join(invalid)
    take(
        "{return Err(Error::SourceCarrierMismatch);}let candidates=expected.proofs.indexed_theorems.iter().enumerate().filter(|(_,row)|{"
    )
    take(
        "actual.source_contract.same_identity_as(&module.identities,&row.source_contract,&expected.identities,)"
    )
    criteria = [
        "same_source(m.identities,&actual.source_contract,e.identities,&row.source_contract)"
    ]
    for name in ["ensure_ordinal", "evidence_source_position"]:
        expr = f"actual.{name}==row.{name}"
        take("&&" + expr)
        criteria.append(expr)
    take(
        "&&module.identities.text(actual.type_identity).filter(|text|!text.is_empty())==expected.identities.text(row.type_identity).filter(|text|!text.is_empty())"
    )
    criteria.append(
        "same_text(m.identities,actual.type_identity,e.identities,row.type_identity)"
    )
    tags["MATCH"] = " && ".join(criteria)
    take(
        "}).collect::<Vec<_>>();let [(position,trusted)]=candidates.as_slice() else {return Err(Error::SourceCarrierMismatch);};",
        "UNIQUE",
        "if first.is_some(){return Err(());}",
    )
    guard("matched[*position]", "SourceCarrierMismatch", "USED", "matched[position]")
    take("matched[*position]=true;", "MARK", "matched.set(position,true);")
    decode = []
    for local, row in [("decoded", "actual"), ("expected_judgment", "trusted")]:
        call = f"let {local}=decode_mathematical_certificate(&{row}.certificate)"
        take(call + ".map_err(Error::Wire)?;")
        decode.append(call + ".map_err(|_|())?;")
    tags["DECODE"] = "\n".join(decode)
    closed = "!decoded.certificate.context.is_empty() || !expected_judgment.certificate.context.is_empty() || decoded.certificate.level_arity != expected_judgment.certificate.level_arity"
    guard(closed, "OpenContext", "CLOSED", closed)
    key = "mathematical_carrier_key(&{0}.arena,&{0}.certificate{1})"
    take(
        "if"
        + key.format("decoded", "")
        + ".map_err(Error::Wire)?!="
        + key.format("expected_judgment", ",")
        + ".map_err(Error::Wire)?{return Err(Error::KernelCarrierMismatch);}"
    )
    tags["KEY"] = (
        "let actual_key="
        + key.format("decoded", "")
        + ".map_err(|_|())?;\nlet expected_key="
        + key.format("expected_judgment", "")
        + ".map_err(|_|())?;\nif diff_key(&actual_key,expected_key.as_slice()) {return Err(());}"
    )
    take(
        "pending.push((decoded,actual,grants(trusted)?));}",
        "GRANT",
        "grants(run,i,trusted)",
    )
    take("let judgments=pending.iter().map(|(decoded,_,_)|(")
    take("&decoded.arena,", "ARENA", "decoded.arena")
    take("&decoded.certificate", "INPUT", "decoded.certificate")
    take(")).collect::<Vec<_>>();")
    take(
        "verify_mathematical_certificates(&judgments,budget).map_err(Error::KernelBatch)?;",
        "BATCH",
        "batch(arena,budget,&judgments).map_err(|_|())?;",
    )
    take("for (decoded,actual,granted) in &pending {")
    closure = "let closure=certificate_assumption_closure(&decoded.arena,&decoded.certificate);"
    take(closure, "CLOSURE", closure)
    guard(
        "closure.iter().copied().collect::<Vec<_>>()!=actual.assumption_closure",
        "KernelCarrierMismatch",
        "ATTACHED",
        "closure_differs(&closure,&actual.assumption_closure)",
    )
    take(
        "let ungranted=closure.difference(granted).copied().collect::<BTreeSet<_>>();",
        "DIFFERENCE",
        "let ungranted=difference(&closure,granted);",
    )
    guard(
        "!ungranted.is_empty()",
        "UngrantedAssumptions(ungranted)",
        "UNGRANTED",
        "!ungranted.is_empty()",
    )
    take("}Ok(())")
    if body:
        raise ValueError(f"unconsumed code {body}")
    return tags


def program(compiler):
    if compiler.resolve() != (ROOT / ".omega").resolve():
        raise ValueError(
            "batch source reader requires the project's pinned .omega checkout"
        )
    tags = source_projection(compiler)
    frame = (HERE / "Roots.rs.in").read_text()
    for tag, literal in tags.items():
        marker = "@@" + tag + "@@"
        if frame.count(marker) != 1:
            raise ValueError(marker)
        frame = frame.replace(marker, literal)
    if "@@" in frame:
        raise ValueError("missing source projection")
    return batch_program(compiler, reviewed()) + "\n" + frame


def check(verus, compiler, out):
    model = program(compiler)
    verify_case(verus, out, "indexed", model)
    controls = [
        (
            "missing_expected_row",
            "prepare_roster",
            "if m.rows.len()!=e.rows.len()",
            "if false",
            "invariant",
        ),
        (
            "invalid_evidence_position",
            "valid_source",
            "actual.evidence_source_position as usize>=actual.source_contract.parameter_count",
            "false",
            "postcondition",
        ),
        (
            "unnamed_source",
            "valid_source",
            "!name_present(m.identities,actual.source_contract.semantic_declaration)",
            "false",
            "postcondition",
        ),
        (
            "other_declaration",
            "candidate",
            "same_source(m.identities,&actual.source_contract,e.identities,&row.source_contract)",
            "true",
            "postcondition",
        ),
        (
            "other_ensure",
            "candidate",
            "actual.ensure_ordinal==row.ensure_ordinal",
            "true",
            "postcondition",
        ),
        (
            "other_evidence",
            "candidate",
            "actual.evidence_source_position==row.evidence_source_position",
            "true",
            "postcondition",
        ),
        (
            "wrong_type_table",
            "candidate",
            "same_text(m.identities,actual.type_identity,e.identities,row.type_identity)",
            "same_text(m.identities,actual.type_identity,m.identities,row.type_identity)",
            "postcondition",
        ),
        (
            "accept_last_candidate",
            "find_expected",
            "if first.is_some(){return Err(());}",
            "",
            "invariant",
        ),
        (
            "reuse_expected",
            "prepare_roster",
            "if matched[position] {return Err(());}",
            "",
            "precondition",
        ),
        (
            "open_context",
            "prepare_item",
            "!decoded.certificate.context.is_empty() || !expected_judgment.certificate.context.is_empty() ||",
            "",
            "postcondition",
        ),
        (
            "key_with_itself",
            "prepare_item",
            "diff_key(&actual_key,expected_key.as_slice())",
            "diff_key(&actual_key,actual_key.as_slice())",
            "postcondition",
        ),
        (
            "grants_from_actual",
            "prepare_item",
            "let granted=grants(run,i,trusted)?;",
            "let granted=grants(run,i,actual)?;",
            "postcondition",
        ),
        (
            "skip_batch",
            "verify_indexed",
            "batch(arena,budget,&judgments).map_err(|_|())?;",
            "",
            "invariant",
        ),
        (
            "wrong_batch_arena",
            "verify_indexed",
            "judgments.push((decoded.arena.initial,certificate));",
            "judgments.push((0,certificate));",
            "assertion failed",
        ),
        (
            "ignore_closure_member",
            "closure_differs",
            "if pos==claimed.len() || *item!=claimed[pos]",
            "if pos==claimed.len()",
            "invariant",
        ),
        (
            "skip_claimed_closure",
            "verify_closure",
            "if closure_differs(&closure,&actual.assumption_closure)",
            "if false",
            "postcondition",
        ),
        (
            "grant_every_dependency",
            "verify_closure",
            "let ungranted=difference(&closure,granted);",
            "let ungranted=difference(&closure,&closure);",
            "assertion failed",
        ),
    ]
    for name, function, before, after, diagnostic in controls:
        source = out / (name + ".rs")
        source.write_text(replace_once(model, before, after), encoding="utf-8")
        run = subprocess.run(
            [
                verus,
                "--crate-type=lib",
                "--verify-root",
                "--verify-function",
                function,
                source,
            ],
            check=False,
            capture_output=True,
            text=True,
        )
        report = run.stdout + run.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if (
            run.returncode == 0
            or diagnostic not in report
            or "rlimit) exceeded" in report
            or not re.search(
                r"^verification results:: \d+ verified, 1 errors \(partial verification",
                report,
                re.MULTILINE,
            )
        ):
            raise RuntimeError(
                f"expected a failed proof of {function} in {name}:\n{report}"
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", required=True, type=Path)
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/indexed-roots")
    args = parser.parse_args()
    check(args.verus, args.compiler, args.out)
