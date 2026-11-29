"""Check the types built for native recursive branches at the pinned Omega revision."""

import argparse
import os
import re
import subprocess
from pathlib import Path

from soundness.conversion.check import replace
from soundness.iota.check import ROOT, source
from soundness.iota_formation import methods, raw_instantiation, sites
from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent
COMMON = "propext, Quot.sound"
AXIOMS = {
    "Transport": (
        "Transport",
        "index_insert index_two single_ren single_typed two_ren two_typed target_formed single_from_indices two_from_indices retained_dependency",
    ),
    "Bridge": (
        "Bridge",
        "motive_index minor_output ih_index ih_domain field_domain tail_index",
    ),
    "MinorTyping": ("Minor", "goal_formed description_formed specialize"),
    "Methods": ("Minor", "generated_exact generated_formed checked_method_application"),
    "FieldTyping": (
        "Minor",
        "decode_shift field_domain_sorted generated_field recursive_template",
    ),
    "TemplateAgreement": (
        "TemplateAgreement",
        "ordinary_slots recursive_slots ordinary_template recursive_template append_indices append_lookup packed_under recursive_under ordinary_under closed_template swapped_field_changes",
    ),
    "Specialization": ("Specialization", "field_agreement child_template_agreement"),
    "RawInstantiation": (
        "RawInstantiation",
        "argument_order read_replace run_exact generated_child run_typed",
    ),
    "MethodReduction": ("Minor", "checked_inputs children_match successful_method"),
    "ChildTyping": (
        "ChildTyping",
        "spines_typed variables_decode local_variable_typed telescope_typed canonical_shape canonical_child_typed successful_child_typed run_child_typed discharge_demand functional_field",
    ),
    "RecursiveMethod": (
        "RecursiveMethod", "open_field_branch typed_telescope reduced_child reduced_method",
    ),
    "RecursiveSequence": (
        "RecursiveSequence", "reduced_method_sequence two_fields dependent_result_order",
    ),
    "TypedStep": ("TypedStep", "recursive_demands operand_demands typed_step"),
    "Block": (
        "Block",
        "identity_constant goal_code method_code methods_formed full_recursor_type",
    ),
    "Example": (
        "Example",
        "successor_requires context_formed successor_formed successor_decodes successor_applied successor_result_distinguishes_major wrong_constructor_universe",
    ),
    "GrantTrees": ("GrantTrees", "lift_preserves occurrence sibling_trees"),
    "StepExample": ("StepExample", "context_formed successor_step"),
}
ONLY_PROPEXT = {
    "RecursiveSequence.two_fields",
    "RecursiveSequence.dependent_result_order",
    "RecursiveMethod.open_field_branch",
    "RawInstantiation.argument_order",
    "GrantTrees.lift_preserves",
    "Example.successor_requires",
    "Example.context_formed",
    "StepExample.context_formed",
    "Example.successor_decodes",
    "Example.successor_result_distinguishes_major",
    "Example.wrong_constructor_universe",
    "Block.goal_code",
    "Block.method_code",
    "TemplateAgreement.append_indices",
    "TemplateAgreement.swapped_field_changes",
}


def check(lean, compiler, out, substitution, telescope, assembly, hypothesis, family):
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"Expected Lean {LEAN_COMMIT}")
    src = source(compiler)
    out.mkdir(parents=True, exist_ok=True)
    sites.check(lean, src, out)
    deps = [out, substitution, telescope, assembly, hypothesis, family]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in deps))

    def run(name, code, failure=None):
        (out / (name + ".lean")).write_text(code, encoding="utf-8")
        result = subprocess.run(
            [lean, "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
            cwd=out,
            env=env,
            capture_output=True,
            encoding="utf-8",
            check=False,
        )
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if failure:
            if not result.returncode or not re.search(
                re.escape("'Omega.IotaFormation." + failure + "' depends on axioms: [")
                + r"[^\]]*sorryAx",
                report,
            ):
                raise RuntimeError(
                    f"Expected {name} to invalidate {failure}:\n{report}"
                )
            return
        namespace, names = AXIOMS[name]
        expected = []
        for short in names.split():
            theorem = namespace + "." + short
            if theorem == "ChildTyping.canonical_shape":
                expected.append(
                    f"'Omega.IotaFormation.{theorem}' does not depend on any axioms"
                )
                continue
            axioms = "propext" if theorem in ONLY_PROPEXT else COMMON
            if theorem in {
                "GrantTrees.occurrence",
                "GrantTrees.sibling_trees",
                "RawInstantiation.read_replace",
                "RawInstantiation.run_exact",
                "RawInstantiation.generated_child",
                "RawInstantiation.run_typed",
                "RecursiveMethod.typed_telescope",
                "RecursiveMethod.reduced_child",
                "RecursiveMethod.reduced_method",
                "RecursiveSequence.reduced_method_sequence",
            }:
                axioms = "propext, Classical.choice, Quot.sound"
            expected.append(
                f"'Omega.IotaFormation.{theorem}' depends on axioms: [{axioms}]"
            )
        if result.returncode or re.sub(r",\n +", ", ", report).splitlines() != expected:
            raise RuntimeError(f"Failed to certify {name}:\n{report}")

    substitution_source = raw_instantiation.substitution_source(compiler)
    for name in AXIOMS:
        if name == "Methods":
            code = methods.project(src)
        elif name == "RawInstantiation":
            code = raw_instantiation.project(src, substitution_source)
        else:
            code = (HERE / (name + ".lean")).read_text(encoding="utf-8")
        run(name, code)
    for name, before, after, failed in (
        (
            "CaptureLocal", "Ok(shift(arena, argument, 0, scope))",
            "Ok(shift(arena, argument, 0, 0))", "read_replace",
        ),
        (
            "CaptureOuter", "let lifted = shift(arena, argument, 0, outer);",
            "let lifted = shift(arena, argument, 0, 0);", "run_exact",
        ),
    ):
        changed = raw_instantiation.project(src, replace(substitution_source, before, after))
        run(name, changed, "RawInstantiation." + failed)
    branch = (HERE / "RecursiveMethod.lean").read_text(encoding="utf-8")
    sequence = (HERE / "RecursiveSequence.lean").read_text(encoding="utf-8")
    for name, before, after, target in (
        (
            "ReverseChildHistory",
            "vector (slots prev ++ (slots b.fields).take (nf-j))",
            "vector ((slots b.fields).take (nf-j) ++ slots prev)",
            "reduced_method_sequence",
        ),
        (
            "ReverseMethodChildren",
            "result = some (branchExample false) ∧",
            "result = some (branchExample true) ∧",
            "two_fields",
        ),
        (
            "LosePreviousResult",
            "let body := Raw.pi (.var 1) (.app (.var 1) (.var 0))",
            "let body := Raw.pi (.var 0) (.app (.var 1) (.var 0))",
            "dependent_result_order",
        ),
    ):
        run(name, replace(sequence, before, after), "RecursiveSequence." + target)
    run(
        "ForgetRecursiveOperand",
        replace(branch, "(sub (Fin.cases t w.allArgs.lookup) B) := by",
                "(sub (Fin.cases (.univ .strict (.lit 0)) w.allArgs.lookup) B) := by"),
        "RecursiveMethod.reduced_method",
    )
    run(
        "CapturePrecedingField",
        replace(branch, "result = some (branchResult (.app (.var 3) (.var 0)))",
                "result = some (branchResult (.app (.var 2) (.var 0)))"),
        "RecursiveMethod.open_field_branch",
    )
    run(
        "DiscardShiftedTree",
        replace(
            (HERE / "GrantTrees.lean").read_text(encoding="utf8"),
            "| .shift c a t => lift (realize l t) c a",
            "| .shift c _ _ => .var c",
        ),
        "GrantTrees.occurrence",
    )
    start = src.index("for (c, ctor) in ctors.iter().enumerate() {")
    end = src.index("minor_tys.push(minor);", start)
    tests = [
        ("ChangeOwner", "nm - 1 - ctor.target_inductive", "nm - 1 - c"),
        (
            "ChangeConstructor",
            "declaration: base + (nm + c) as u32",
            "declaration: base + c as u32",
        ),
        ("ReapplyOutput", "argument: shifted_all,", "argument: shifted_p,"),
        ("WrongChildField", "(r + q + (nf - 1 - j))", "(r + q + j)"),
        (
            "WrongChildMotive",
            "nm - 1 - rec.target_inductive",
            "nm - 1 - ctor.target_inductive",
        ),
        (
            "ExchangeChild",
            "function: ih,\n                argument: f_app,",
            "function: f_app,\n                argument: ih,",
        ),
        (
            "ReverseFieldBinders",
            "ctor.field_types.iter().enumerate().rev()",
            "ctor.field_types.iter().enumerate()",
        ),
        (
            "ReverseHypotheses",
            "ctor.recursive_fields.iter().enumerate().rev()",
            "ctor.recursive_fields.iter().enumerate()",
        ),
        (
            "ReverseLocalBinders",
            "rec.arg_binders.iter().enumerate().rev()",
            "rec.arg_binders.iter().enumerate()",
        ),
    ]
    for name, old, new in tests:
        altered = src[:start] + replace(src[start:end], old, new) + src[end:]
        run(name, methods.project(altered), "Minor.generated_exact")
    run(
        "WrongEncodedShift",
        replace(
            (HERE / "Bridge.lean").read_text(encoding="utf-8"),
            ":= lift t cut amount",
            ":= lift t amount cut",
        ),
        "Bridge.ih_domain",
    )
    run(
        "WrongCutoff",
        replace(
            (HERE / "Transport.lean").read_text(encoding="utf-8"),
            "if i < cutoff then i else i+amount",
            "if i ≤ cutoff then i else i+amount",
        ),
        "Transport.index_insert",
    )
    example = (HERE / "Example.lean").read_text(encoding="utf-8")
    statement, proof = example.split("theorem successor_applied :", 1)
    claim, remaining = proof.split(" := by", 1)
    claim = replace(
        claim, "(.app (.var 1) (.app (.var 3) (.var 4)))", "(.app (.var 1) (.var 4))"
    )
    run(
        "WrongResultMajor",
        statement + "theorem successor_applied :" + claim + " := by" + remaining,
        "Example.successor_applied",
    )
    step = (HERE / "StepExample.lean").read_text(encoding="utf-8")
    run(
        "WrongStepResult",
        replace(
            step,
            "some rawOut ∧ HasType 0 Γ result motiveAtSucc",
            "some rawOut ∧ HasType 0 Γ result (.app (.var 2) (.var 5))",
        ),
        "StepExample.successor_step",
    )
    run(
        "MissingStepHypothesis",
        replace(
            step,
            "private def rawOut : Raw := .app (.app method (.var 5)) rawIH",
            "private def rawOut : Raw := .app method (.var 5)",
        ),
        "StepExample.successor_step",
    )
    print(
        "Verified recursive method construction, scoped templates and the types of reduced branches.",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/iota-formation")
    for flag, folder in (
        ("substitution", "term-substitution"),
        ("telescope", "telescope"),
        ("assembly", "iota"),
        ("hypothesis", "iota-hypothesis"),
        ("family", "iota-family-type"),
    ):
        parser.add_argument("--" + flag, type=Path, default=ROOT / ".out" / folder)
    a = parser.parse_args()
    check(
        a.lean,
        a.compiler,
        a.out,
        a.substitution,
        a.telescope,
        a.assembly,
        a.hypothesis,
        a.family,
    )
