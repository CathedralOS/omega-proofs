"""Check the Rust universe constructors and the sort kinds chosen by typing."""

import argparse
import os
import re
import subprocess
from pathlib import Path

from soundness.closure.check_rust import compact, exact, unique
from soundness.conversion.check import replace
from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MATH = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/"
BLOBS = {
    "term.rs": "7e6eba1ae313e134feae22aefa0662d68a3526f0",
    "typing.rs": "2d3033af1165a8de3eb9eae58c91b1d8c476c823",
}


def source(compiler):
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    if git("rev-parse", "HEAD") != (ROOT / "omega-revision").read_text().strip():
        raise ValueError("Expected the pinned Omega checkout")
    texts = []
    for name, blob in BLOBS.items():
        path = MATH + name
        if (
            git("rev-parse", "HEAD:" + path) != blob
            or git("hash-object", "--path", path, path) != blob
        ):
            raise ValueError(f"Review the universe formation code in {path}")
        texts.append((compiler / path).read_text(encoding="utf-8"))
    return texts


def project(term, typing):
    names = {"Type": ".relevant", "Strict": ".strict"}
    pair = {"domain": "d", "codomain": "c"}
    exact(
        term,
        "pub enum Level { Constant(u32), Parameter(u32), Successor(Box<Level>), Maximum(Box<Level>, Box<Level>), }",
    )
    add, symbolic = unique(
        compact(term),
        r"pubfnsuccessor\(self\)->Option<Level>\{matchself\{Level::Constant\(value\)=>value\.checked_add\((\d+)\)\.map\(Level::Constant\),_=>Some\((Level::Successor\(Box::new\(self\)\)|self)\),\}\}",
    )
    fold, left, right = unique(
        compact(term),
        r"pubfnmaximum\(self,other:Level\)->Level\{match\(self,other\)\{\(Level::Constant\(left\),Level::Constant\(right\)\)=>Level::Constant\(left\.(max|min)\(right\)\),\(left,right\)=>Level::Maximum\(Box::new\((\w+)\),Box::new\((\w+)\)\),\}\}",
    )
    exact(term, "Sort::Type(level) | Sort::Strict(level) => level.clone(),")
    leaf = unique(
        typing,
        r"Term::Sort\(sort\) => \{\s*check_level\(context\.level_arity\(\), &sort\.level\(\)\)\?;\s*let level = sort\.level\(\)\.successor\(\)\.ok_or\(CoreError::LevelOverflow\)\?;\s*Ok\(arena\.insert\(Term::Sort\(Sort::(Type|Strict)\(level\)\)\)\)\s*\}",
    )
    block = unique(
        typing,
        r"(let level = \w+_sort\.level\(\)\.maximum\(\w+_sort\.level\(\)\);.*?inferred = arena\.insert\(Term::Sort\(sort\)\);)",
    )
    operands = unique(
        block, r"let level = (\w+)_sort\.level\(\)\.maximum\((\w+)_sort\.level\(\)\);"
    )
    kinds = unique(
        compact(block),
        r"letsort=matchformation\{Formation::Pi=>matchcodomain_sort\{Sort::Strict\(_\)=>Sort::(\w+)\(level\),Sort::Type\(_\)=>Sort::(\w+)\(level\),\},Formation::Sigma=>match\(domain_sort,codomain_sort\)\{\(Sort::Strict\(_\),Sort::Strict\(_\)\)=>Sort::(\w+)\(level\),_=>Sort::(\w+)\(level\),\},\};",
    )
    tags = {
        "ADD": add,
        "SYMBOLIC": ".next symbolic" if symbolic.startswith("Level::") else "symbolic",
        "FOLD": {"min": "min", "max": "max"}[fold],
        "LEFT": {"left": "left", "right": "right"}[left],
        "RIGHT": {"left": "left", "right": "right"}[right],
        "DOM": pair[operands[0]],
        "COD": pair[operands[1]],
        "SORTKIND": names[leaf],
    }
    tags.update(
        zip(("PISTRICT", "PITYPE", "SIGSTRICT", "SIGTYPE"), [names[k] for k in kinds])
    )
    text = (HERE / "FormationLevels.lean.in").read_text(encoding="utf-8")
    for key, value in tags.items():
        text = text.replace("@@" + key + "@@", value)
    if "@@" in text:
        raise ValueError("Unfilled universe operation")
    return text


def check(lean, compiler, out, substitution):
    out.mkdir(parents=True, exist_ok=True)
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError("Expected the pinned Lean compiler")
    term, typing = source(compiler)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in (out, substitution)),
    )

    def build(name, code, expected=None):
        (out / (name + ".lean")).write_text(code, encoding="utf-8")
        run = subprocess.run(
            [lean, "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
            check=False,
            cwd=out,
            env=env,
            capture_output=True,
            encoding="utf-8",
        )
        log = run.stdout + run.stderr
        (out / (name + ".log")).write_text(log, encoding="utf-8")
        if expected:
            failed = rf"'Omega\.FormationLevels\.{expected}' depends on axioms: \[[^\]]*\bsorryAx\b"
            if not run.returncode or not re.search(failed, log):
                raise ValueError(f"Mutation failed to distinguish {expected}:\n{log}")
        elif run.returncode or "sorryAx" in log:
            raise ValueError(f"Lean rejected {name}:\n{log}")
        return log

    build(
        "UniverseLevels",
        (HERE.parent / "levels/UniverseLevels.lean").read_text(encoding="utf-8"),
    )
    report = build("FormationLevels", project(term, typing))
    names = [
        "maximum_denote",
        "successor_denote",
        "maximum_scoped",
        "successor_scoped",
        "maximum_fits",
        "successor_fits",
        "overflow_iff",
        "leaf_typing",
        "pi_typing",
        "sigma_kind_level",
        "symbolic_past_u32",
        "maximum_normalized",
        "successor_normalized",
    ]
    expected = []
    for name in names:
        axioms = (
            "propext, Quot.sound"
            if name in {"overflow_iff", "maximum_normalized"}
            else "propext"
        )
        expected.append(f"'Omega.FormationLevels.{name}' depends on axioms: [{axioms}]")
    if report.splitlines() != expected:
        raise ValueError(f"Unexpected theorem or axiom report:\n{report}")
    controls = [
        (
            "WrongIncrement",
            term,
            "value.checked_add(1)",
            "value.checked_add(2)",
            "successor_denote",
        ),
        (
            "DropSymbolicSuccessor",
            term,
            "Some(Level::Successor(Box::new(self)))",
            "Some(self)",
            "successor_denote",
        ),
        ("FoldMinimum", term, "left.max(right)", "left.min(right)", "maximum_denote"),
        (
            "DuplicateLeft",
            term,
            "Level::Maximum(Box::new(left), Box::new(right)),",
            "Level::Maximum(Box::new(left), Box::new(left)),",
            "maximum_denote",
        ),
        (
            "ForgetDomain",
            typing,
            "domain_sort.level().maximum(codomain_sort.level())",
            "codomain_sort.level().maximum(codomain_sort.level())",
            "pi_typing",
        ),
        (
            "StrictSigma",
            typing,
            "_ => Sort::Type(level),",
            "_ => Sort::Strict(level),",
            "sigma_kind_level",
        ),
        (
            "RelevantPi",
            typing,
            "Sort::Strict(_) => Sort::Strict(level),",
            "Sort::Strict(_) => Sort::Type(level),",
            "pi_typing",
        ),
        (
            "StrictSort",
            typing,
            "Ok(arena.insert(Term::Sort(Sort::Type(level))))",
            "Ok(arena.insert(Term::Sort(Sort::Strict(level))))",
            "leaf_typing",
        ),
    ]
    for name, original, old, new, theorem in controls:
        changed = replace(original, old, new)
        inputs = (changed, typing) if original is term else (term, changed)
        build(name, project(*inputs), theorem)
    print(
        f"Verified universe successor, maximum, Pi/Sigma kinds and sort-leaf formation. Refused {len(controls)} source changes.",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/formation-levels")
    parser.add_argument(
        "--substitution", type=Path, default=ROOT / ".out/term-substitution"
    )
    args = parser.parse_args()
    check(args.lean, args.compiler, args.out, args.substitution)
