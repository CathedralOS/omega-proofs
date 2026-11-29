"""Compare identical binder terms in the Lean engine and the public Rust kernel."""

import argparse
import json
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
import verify

CASES = (
    "first-operand",
    "second-operand",
    "wrong-operand",
    "nonfunction",
    "nested-lambda",
    "symbolic-universes",
    "unbound-level",
    "cert-identity",
    "cert-changed-request",
    "cert-matched-false",
    "cert-valid-annotation",
    "cert-bad-annotation",
    "eta-left",
    "eta-right",
    "eta-other-left",
    "eta-other-right",
    "eta-under-lambda",
    "eta-ill-left",
    "eta-ill-right",
    "cert-family-eta",
    "cert-family-changed-request",
    "cert-family-matched-false",
    "cert-strict-family",
    "cert-relevant-family",
    "cert-strict-changed-key",
    "cert-relevant-p-strict-output",
    "cert-strict-invalid-operand",
    "eta-neutral-heads",
    "eta-neutral-heads-reversed",
    "eta-neutral-wrong-leaf",
    "eta-neutral-wrong-head",
    "eta-neutral-dependent",
    "cross-fiber-strict",
    "cross-fiber-relevant",
    "cert-cross-fiber-strict",
    "cert-cross-fiber-relevant",
    "cert-cross-fiber-key",
    "unrelated-direct-strict",
    "unrelated-direct-strict-swapped",
    "unrelated-direct-relevant",
    "unrelated-app-strict-left",
    "unrelated-app-relevant-left",
    "eta-specialized-strict",
    "eta-specialized-strict-reverse",
    "eta-specialized-relevant",
    "eta-specialized-relevant-reverse",
    "cert-specialized-strict",
    "cert-specialized-relevant",
    "eta-both-reversed",
    "eta-result-nested",
    "eta-result-nested-reverse",
    "eta-result-wrong-function",
    "cert-eta-result-nested",
    "cert-eta-result-wrong-function",
    "eta-fiber-bodies-strict",
    "eta-fiber-bodies-strict-reverse",
    "eta-fiber-bodies-relevant",
    "eta-fiber-bodies-relevant-reverse",
    "eta-distinct-domains",
    "eta-distinct-domains-reverse",
    "eta-distinct-domains-other",
    "eta-distinct-domains-other-reverse",
    "cert-distinct-eta",
    "cert-distinct-eta-other",
    "eta-beta-domains",
    "eta-beta-domains-reverse",
    "eta-strict-native-domain",
    "eta-strict-native-domain-reverse",
    "eta-strict-native-domain-other",
    "eta-strict-native-domain-other-reverse",
    "cert-strict-native-domain",
    "cert-strict-native-domain-other",
    "eta-strict-input-relevant-fibers",
    "eta-strict-input-relevant-fibers-reverse",
    "cert-strict-input-relevant-fibers",
    "eta-relevant-input-strict-fibers",
    "eta-relevant-input-strict-fibers-reverse",
    "cert-relevant-input-strict-fibers",
    "eta-dual-fiber",
    "eta-dual-fiber-reverse",
    "eta-dual-fiber-other",
    "eta-dual-fiber-other-reverse",
    "cert-eta-dual-fiber",
    "cert-eta-dual-fiber-reverse",
    "cert-eta-dual-fiber-other",
    "pair-strict-components",
    "pair-first-relevant",
    "pair-second-relevant",
    "pair-dependent-eta-left",
    "pair-dependent-eta-right",
    "dependent-second-projection",
)


def check(lean, compiler, out, substitution, index_typing, levels, formation_typing):
    compiler = compiler.resolve()
    pin = (ROOT / "omega-revision").read_text().strip()
    if (
        verify.run(["git", "-C", compiler, "rev-parse", "HEAD"]).strip() != pin
        or verify.run(["git", "-C", compiler, "status", "--porcelain"]).strip()
    ):
        raise ValueError("Comparison requires the clean pinned Omega checkout")
    if verify.LEAN_COMMIT not in verify.run([lean, "--version"]):
        raise ValueError("Comparison requires pinned Lean")
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(
            str(p.resolve())
            for p in (formation_typing / "dependent-pairs", formation_typing / "consistency", formation_typing, levels, index_typing, substitution)
        ),
    )
    observed = verify.run([lean, "-DwarningAsError=true", HERE / "Cases.lean"], env=env)
    rows = [line.split("\t") for line in observed.splitlines()]
    if tuple(row[0] for row in rows) != CASES or any(
        len(row)
        != (7 if row[0].startswith(("eta-", "cross-fiber-", "unrelated-", "pair-")) else 5)
        for row in rows
    ):
        raise ValueError(f"Unexpected Lean observations:\n{observed}")
    by_name = {row[0]: row for row in rows}
    strict = by_name["cert-strict-family"]
    relevant = by_name["cert-relevant-family"]
    changed = by_name["cert-strict-changed-key"]
    strict_rows = [
        strict,
        relevant,
        changed,
        by_name["cert-relevant-p-strict-output"],
        by_name["cert-strict-invalid-operand"],
    ]
    if [row[-1] for row in strict_rows] != [
        "accepted",
        "type A v 3 v 1 A v 3 v 2",
        "carrier",
        "type A v 3 v 1 A v 3 v 2",
        "argument v 3 P v 3 T l 0",
    ]:
        raise ValueError("Unexpected strict-family outcomes or error operands")
    if any(
        a.replace("S l 0", "T l 0", 1) != b
        for a, b in zip(strict[1:4], relevant[1:4], strict=True)
    ):
        raise ValueError("The paired certificates must differ only in P's sort")
    if strict[2:4] != changed[2:4] or strict[1] == changed[1]:
        raise ValueError(
            "The changed request must reuse the exact accepted certificate"
        )
    strict_fiber, relevant_fiber = (
        by_name["cross-fiber-strict"],
        by_name["cross-fiber-relevant"],
    )
    if (
        strict_fiber[1:2] + strict_fiber[3:6]
        != relevant_fiber[1:2] + relevant_fiber[3:6]
    ):
        raise ValueError(
            "Only the context may change between the two fiber observations"
        )
    if strict_fiber[2].replace("|P v 0 S l 0|", "|P v 0 T l 0|") != relevant_fiber[2]:
        raise ValueError("The two fiber contexts must differ only in F's result sort")
    strict_cert = by_name["cert-cross-fiber-strict"]
    relevant_cert = by_name["cert-cross-fiber-relevant"]
    key_control = by_name["cert-cross-fiber-key"]
    for a, b in zip(strict_cert[1:4], relevant_cert[1:4], strict=True):
        if a.replace("P v 0 S l 0", "P v 0 T l 0", 1) != b:
            raise ValueError(
                "The closed strict/relevant twins must differ only in F's output sort"
            )
    if key_control[1] == strict_cert[1] or key_control[2:4] != strict_cert[2:4]:
        raise ValueError("The changed caller must reuse the exact strict certificate")
    for family, index, old_sort, new_sort in (
        ("strict-input-relevant-fibers", 3, "P v 2 S l 0", "P v 2 T l 0"),
        ("relevant-input-strict-fibers", 0, "S l 0", "T l 0"),
    ):
        for suffix in ("", "-reverse"):
            original = by_name["eta-strict-native-domain" + suffix]
            candidate = by_name["eta-" + family + suffix]
            bindings = original[2].split("|")
            if bindings[index] != old_sort:
                raise ValueError("Unexpected source domain for " + family)
            bindings[index] = new_sort
            if (
                bindings != candidate[2].split("|")
                or original[1:2] + original[3:6] != candidate[1:2] + candidate[3:6]
            ):
                raise ValueError(
                    "Only the indicated sort should differ in " + family + suffix
                )
        original = by_name["cert-strict-native-domain"]
        candidate = by_name["cert-" + family]
        for before, after in zip(original[1:4], candidate[1:4], strict=True):
            # The first slot is the domain of the enclosing Pi or lambda.
            if index == 0:
                if not before.startswith(("P " + old_sort, "L " + old_sort)):
                    raise ValueError(
                        "Unexpected first binder in the closed eta fixture"
                    )
                expected = before[:2] + new_sort + before[2 + len(old_sort) :]
            else:
                if before.count(old_sort) != 1:
                    raise ValueError(
                        "The context must contain a single matching domain"
                    )
                expected = before.replace(old_sort, new_sort, 1)
            if expected != after:
                raise ValueError(
                    "The closed evidence differs outside the selected sort: " + family
                )
    inputs = out / "observations.tsv"
    inputs.write_text(observed, encoding="utf8")
    source = compiler / "source-rust/subsystems/compiler"
    deps = {
        "mathematical-kernel": "psi/semantics/proofs/mathematical",
        "semantic-vocabulary": "foundation/semantic-records",
        "terminal-wire": "psi/artifact/wire",
    }
    manifest = out / "Cargo.toml"
    manifest.write_text(
        '[package]\nname="omega-formation-comparison"\nversion="0.1.0"\nedition="2024"\n'
        '[[bin]]\nname="formation-comparison"\npath='
        + json.dumps((HERE / "Compare.rs").as_posix())
        + "\n[dependencies]\n"
        + "\n".join(
            f"{name}={{path={json.dumps((source / rel).as_posix())}}}"
            for name, rel in deps.items()
        )
        + "\n",
        encoding="utf8",
    )
    flags = [
        "--offline",
        "--manifest-path",
        manifest,
        "--target-dir",
        ROOT / "receiver/target",
    ]
    verify.run(["mbx", "clippy", *flags, "--all-targets", "--", "-D", "warnings"])
    report = verify.run(["mbx", "run", *flags, "--", inputs])
    (out / "rust.log").write_text(report, encoding="utf8")
    results = [r for r in report.splitlines() if r.partition("\t")[0] in CASES]
    if results != [row[0] + "\t" + row[-1] for row in rows]:
        raise ValueError(f"Rust did not compare the complete roster:\n{report}")
    # Retain the exact term, context, Pi head and domain. Changing only
    # its scoped codomain variable must break the structural comparison.
    first = rows[0].copy()
    if first[-1] != "ok P v 1 v 2":
        raise ValueError("Review the dependent-result control")
    first[-1] = "ok P v 1 v 1"
    changed = out / "wrong-codomain.tsv"
    changed.write_text("\t".join(first) + "\n", encoding="utf8")
    refusal = verify.run(["mbx", "run", *flags, "--", changed], expected=(101,))
    if "first-operand: Lean result differs from Rust" not in refusal:
        raise ValueError(
            "Changed codomain did not fail at result comparison:\n" + refusal
        )
    (out / "wrong-codomain.log").write_text(refusal, encoding="utf8")
    wrong = relevant.copy()
    wrong[-1] = "type A v 3 v 2 A v 3 v 1"
    changed = out / "swapped-error.tsv"
    changed.write_text("\t".join(wrong) + "\n", encoding="utf8")
    refusal = verify.run(["mbx", "run", *flags, "--", changed], expected=(101,))
    if "cert-relevant-family: closed certificate differs" not in refusal:
        raise ValueError(
            "Swapping expected and actual types must fail at receiver comparison"
        )
    (out / "swapped-error.log").write_text(refusal, encoding="utf8")
    print(
        "Lean and Rust agree on eight inference queries, twenty-nine closed certificates and fifty-four typed conversion comparisons.",
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    p.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    p.add_argument("--out", type=Path, default=ROOT / ".out/formation-comparison")
    for flag, default in [
        ("substitution", "term-substitution"),
        ("index-typing", "index-typing"),
        ("levels", "formation-levels"),
        ("formation-typing", "formation-typing"),
    ]:
        p.add_argument("--" + flag, type=Path, default=ROOT / ".out" / default)
    a = p.parse_args()
    check(
        a.lean,
        a.compiler,
        a.out,
        a.substitution,
        a.index_typing,
        a.levels,
        a.formation_typing,
    )
