"""Check the model of dependent typing, its consistency theorem, and negative controls."""
import argparse
import os
import re
import subprocess
from pathlib import Path

from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODULES = (
    "PairTerms", "UniverseModel", "Interpretation", "Fundamental", "Consistency", "ProductReflection",
    "TypingShape", "OpenContext", "ProductHeads", "SemanticTyping", "SemanticReduction",
    "SemanticComparison", "SemanticCertificate", "SemanticCertificateKeys",
)
AXIOMS = {
    "fundamental": "propext, Classical.choice, Quot.sound",
    "universe_shape": "propext, Quot.sound",
    "universe_typing": "propext, Classical.choice, Quot.sound",
    "universe_conversion": "propext, Classical.choice, Quot.sound",
    "bottom_formed": "propext",
    "empty_element": "propext, Quot.sound",
    "relevant_point": "propext",
    "empty_elimination": "propext, Quot.sound",
    "no_closed_inhabitant": "propext, Classical.choice, Quot.sound",
    "receiver_refuses_bottom": "propext, Classical.choice, Quot.sound",
    "no_generic_element": "propext, Classical.choice, Quot.sound",
    "polymorphic_identity": "propext",
}
REPORTS = {
    "Consistency": AXIOMS,
    "SemanticTyping": {
        "SemanticTyping.Change.products": "propext, Quot.sound",
        **{f"SemanticTyping.Typed.{name}": AXIOMS["fundamental"]
           for name in ("interpret", "of_contextual", "substitute")},
    },
    "SemanticReduction": {
        f"SemanticTyping.{name}": AXIOMS["fundamental"] for name in ("reduce_head", "Checked.app", "Checked.index")
    },
    "SemanticComparison": {
        f"SemanticComparison.{name}": AXIOMS["fundamental"] for name in ("change_at_native_sort", "run_checked", "run_sound")
    },
    "SemanticCertificate": {
        f"SemanticCertificate.{name}": AXIOMS["fundamental"]
        for name in ("checked_witness", "refuses_bottom")
    },
    "SemanticCertificateKeys": {"SemanticCertificate.packet_sound": AXIOMS["fundamental"]},
    "ProductHeads": {
        f"ProductHeads.{name}": AXIOMS["fundamental"]
        for name in ("product_head", "universe_head", "components_or_exposed_application")
    },
    "OpenContext": {
        **{f"OpenContext.{name}": AXIOMS["fundamental"] for name in (
            "every_context", "type_function_disjoint", "type_strict_disjoint", "components_or_application",
            "universe_path", "universe_not_product", "universe_conversion", "universe_formation", "simple_products",
        )},
        "OpenContext.distinct_interpretations": "propext, Quot.sound",
    },
    "ProductReflection": {
        "ProductReflection.decoded_terms_equal": "propext, Quot.sound",
        **{f"ProductReflection.{name}": AXIOMS["fundamental"] for name in
           ("interpret_path", "path_at_simple_types", "closed_simple_products")},
    },
    "TypingShape": {
        f"TypingShape.{name}": AXIOMS["fundamental"] for name in
        ("typings_agree", "function_disjoint", "strict_disjoint", "components_or_application", "closed_components_or_application")
    },
}



def check(lean, out, module_dirs):
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"Expected Lean commit {LEAN_COMMIT}")
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(Path(p).resolve()) for p in [out, *module_dirs]))

    def run(name, body):
        filename = name + ".lean"
        (out / filename).write_text(body, encoding="utf8")
        result = subprocess.run(
            [lean, "-DwarningAsError=true", "-o", name + ".olean", filename],
            cwd=out, env=env, capture_output=True, encoding="utf8",
        )
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf8")
        return result.returncode, report

    for name in MODULES:
        code, report = run(name, (HERE / (name + ".lean")).read_text(encoding="utf8"))
        expected = [
            f"'Omega.Consistency.{theorem}' depends on axioms: [{axioms}]"
            for theorem, axioms in REPORTS.get(name, {}).items()
        ]
        if code or " ".join(report.split()) != " ".join(" ".join(expected).split()):
            raise RuntimeError(f"{name} failed its check:\n{report}")

    source = (HERE / "Consistency.lean").read_text(encoding="utf8")
    for name, old, new, theorem in (
        ("UniverseIsStrict", "j = .relevant ∧ denote ρ l < denote ρ m",
         "j = .strict ∧ denote ρ l < denote ρ m", "universe_typing"),
        ("RetargetClosedRequest",
         "FunctionEtaCertificate.receiveWith mode limit steps depth rounds (Bottom l) attached witness fuel",
         "FunctionEtaCertificate.receiveWith mode limit steps depth rounds attached attached witness fuel",
         "receiver_refuses_bottom"),
    ):
        expected_sites = 2 if name == "RetargetClosedRequest" else 1
        if source.count(old) != expected_sites:
            raise ValueError(f"Review mutation sites for {name}")
        altered = source.replace(old, new)
        if name == "RetargetClosedRequest":
            # Keep l in scope at the original contradiction proof.
            altered = altered.replace("theorem receiver_refuses_bottom :", "theorem receiver_refuses_bottom (l : Level) :")
            altered = altered.replace("no_closed_inhabitant witness (of_contextual p)",
                                      "no_closed_inhabitant (l := l) witness (of_contextual p)")
        code, report = run(name, altered)
        failed = [line for line in report.splitlines() if f"'Omega.Consistency.{theorem}'" in line]
        if not code or len(failed) != 1 or "sorryAx" not in failed[0]:
            raise RuntimeError(f"{name} did not fail at {theorem}:\n{report}")
    for module, name, old, new, theorem in (
        ("SemanticComparison", "ReverseSemanticEta",
         "st child b a)", "st child a b)", "run_sound"),
        ("SemanticComparison", "UseFailedTypeComparison",
         "fuel = some (true,left)) : Change Γ A B", "fuel = some (false,left)) : Change Γ A B", "change_at_native_sort"),
        ("SemanticComparison", "UseNativeArgumentAtChangedDomain",
         "have yA := Typed.convert yD dom.symm", "have yA := yD", "run_sound"),
        ("SemanticCertificate", "AcceptCompletedInequality",
         "| some (true,left) =>", "| some (false,left) =>", "checked_witness"),
        ("ProductHeads", "ReturnApplicationInsteadOfProduct",
         "∃ A B, Steps t (.pi A B)", "∃ f x, Steps t (.app f x)", "product_head"),
        ("OpenContext", "UseEmptyForOpenVariables",
         "abbrev opaqueWorld : World := ⟨true⟩", "abbrev opaqueWorld : World := ⟨false⟩", "every_context"),
        ("ProductReflection", "IgnoreFunctionResult",
         "Same a c ∧ Same b d", "Same a c ∧ True", "closed_simple_products"),
        ("TypingShape", "InspectDomainInsteadOfCodomain",
         "At ρ A A x x ∧ Probe ρ (plug x B) xs b", "At ρ A A x x ∧ Probe ρ A xs b", "typings_agree"),
    ):
        source = (HERE / (module + ".lean")).read_text(encoding="utf8")
        if source.count(old) != 1:
            raise ValueError(f"Review mutation sites for {name}")
        code, report = run(name, source.replace(old, new))
        target = re.escape("Omega.Consistency." + module + "." + theorem)
        if not code or not re.search(rf"'{target}' depends on axioms: \[[^\]]*\bsorryAx\b", report):
            raise RuntimeError(f"{name} did not fail at {theorem}:\n{report}")
    print("Verified dependent interpretation, closed consistency, product reflection, typing separation, "
          "recursive comparison and caller-keyed semantic certificates. All ten changes failed their stated conclusions.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--out", type=Path, default=ROOT / ".out" / "consistency")
    parser.add_argument("--module-path", action="append", required=True, type=Path,
                        help="Directory of verified prerequisites. Repeat in import search order.")
    args = parser.parse_args()
    check(args.lean, args.out, args.module_path)
