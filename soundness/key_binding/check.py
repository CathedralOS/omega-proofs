"""Replace the abstract total carrier encoding in the checked receiver with a partial left inverse."""

import os
from pathlib import Path

import verify
from soundness.batch.check import reviewed
from soundness.importing.check import certificate_code, composed_entry, term_code
from soundness.importing.formation import compose as with_formation
from soundness.importing.receiver import compose as with_receiver
from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def composed_receiver(compiler):
    # The original exporting check has a local builder. Reuse its checked templates
    # and public builders at their pinned source, including the generation snapshot.
    sources = reviewed()
    source = sources["certificate.rs"]
    base = certificate_code(source, sources["signature.rs"], term_code(source))
    snapshot = (HERE.parent / "importing/snapshot.rs.in").read_text(encoding="utf-8")
    body = unique_match(
        source,
        r"fn share_certificate_in_place\(.*?Result<MathematicalCertificate, CoreError> \{(.*?)^    \}",
    )
    record = unique_match(
        body, r"(source_generations\[slot\] = Some\(handle\.generation\(\)\);)"
    )
    base += "\n" + replace_once(
        snapshot, "@@RECORD@@", record.replace("handle.generation()", "handle.1")
    )
    receiver = with_receiver(compiler, composed_entry(compiler, base))
    start = receiver.index(
        "// To recover a unique independently chosen semantic judgment"
    )
    if not receiver[start:].strip().endswith("}\n}"):
        raise ValueError(
            "Review the existing exact-request lemma and receiver module boundary"
        )
    return with_formation(sources["signature.rs"], receiver[:start] + "}\n")


def prepare(compiler):
    code = composed_receiver(compiler)
    code = replace_once(
        code,
        "uninterp spec fn read(bytes:Seq<u8>)->Judgment;\nuninterp spec fn encode(j:Judgment)->Seq<u8>;",
        "uninterp spec fn structural_read(bytes:Seq<u8>)->Option<Judgment>;",
    )
    replacements = [
        (
            "value(r->Ok_0)==read(bytes@)",
            "structural_read(bytes@)==Some(value(r->Ok_0))",
        ),
        (
            "(r->Ok_0)@==encode(judgment(*a,*c))",
            "structural_read((r->Ok_0)@)==Some(judgment(*a,*c))",
        ),
        (
            "(r->Ok_0)@ == encode(carrier(judgment(*arena,*certificate)))",
            "structural_read((r->Ok_0)@)==Some(carrier(judgment(*arena,*certificate)))",
        ),
        ("j==read(certificate@)", "structural_read(certificate@)==Some(j)"),
        ("encode(carrier(j))==key", "structural_read(key)==Some(carrier(j))"),
        (
            """let j=read(certificate@);
            &&& attached(actual,source,key,j)
            &&& kernel_checked(j)
            &&& forall|i:u32| #[trigger] dependencies(j).contains(i) ==> granted.contains(i)""",
            """match structural_read(certificate@) {
                None=>false,
                Some(j)=>{
                    &&& attached(actual,source,key,j)
                    &&& kernel_checked(j)
                    &&& forall|i:u32| #[trigger] dependencies(j).contains(i) ==> granted.contains(i)
                }
            }""",
        ),
    ]
    for before, after in replacements:
        code = replace_once(code, before, after)
    return code + "\n" + (HERE / "binding.rs.in").read_text(encoding="utf-8")


def check(lean, verus, compiler, out, table_dir):
    out.mkdir(parents=True, exist_ok=True)
    if not (table_dir / "Table.olean").is_file():
        raise ValueError(
            "Build the term table proof before the statement-key binding proof"
        )
    env = dict(os.environ, LEAN_PATH=str(table_dir.resolve()))
    framing = HERE.parent / "key_framing/Framing.lean"
    verify.run(
        [lean, "-DwarningAsError=true", "-o", out.resolve() / "Framing.olean", framing],
        env=env,
    )
    env["LEAN_PATH"] = os.pathsep.join([str(table_dir.resolve()), str(out.resolve())])
    model = HERE / "Binding.lean"
    report = verify.run([lean, "-DwarningAsError=true", model], env=env)
    (out / "structural-reader.log").write_text(report, encoding="utf-8")
    for name in ["read_after_write", "projected_success"]:
        expected = f"'Omega.KeyBinding.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in report.splitlines():
            raise ValueError(report)
    source = model.read_text(encoding="utf-8")
    changed = out / "keep_witness_root.lean"
    changed.write_text(
        replace_once(
            source,
            "(fields.1,fields.2.1,fields.2.2.2,fields.2.2.2)",
            "(fields.1,fields.2.1,fields.2.2.1,fields.2.2.2)",
        ),
        encoding="utf-8",
    )
    reject = verify.run(
        [lean, "-DwarningAsError=true", changed], env=env, expected=(1,)
    )
    (out / "keep_witness_root.log").write_text(reject, encoding="utf-8")
    # This changes the emitted proof field while leaving every declaration and expected root intact.
    last_step = source[: source.index("  rfl\n\n#print axioms")].count("\n") + 1
    if f":{last_step}:2: error: Tactic `rfl` failed" not in reject:
        raise ValueError(
            f"Expected the projected-success conclusion to fail:\n{reject}"
        )

    code = prepare(compiler)
    verify_case(verus, out, "bound_request", code)
    controls = [
        (
            "reader_forgets_type",
            "structural_read((r->Ok_0)@)==Some(judgment(*a,*c))",
            "structural_read((r->Ok_0)@).is_some()",
            "postcondition not satisfied",
        ),
        (
            "retain_witness_in_key",
            "term: certificate.expected,",
            "term: certificate.term,",
            "postcondition not satisfied",
        ),
        (
            "key_from_other_judgment",
            "structural_read(key@)==Some(wanted),",
            "structural_read(key@).is_some(),",
            "precondition not satisfied",
        ),
        (
            "compare_only_signature",
            "structural_read(key)==Some(carrier(j))",
            "structural_read(key).is_some() && structural_read(key).unwrap().signature==j.signature",
            "assertion failed",
        ),
    ]
    for name, before, after, diagnostic in controls:
        verify_case(verus, out, name, replace_once(code, before, after), diagnostic)
