"""Check the lambda inference continuations against Regularity and the scoped typing judgment."""

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from soundness.application_typed.check import source_at_pin
from soundness.inductive.check import replace


def match(s, rx):
    m = re.fullmatch(rx, s.strip(), flags=re.DOTALL)
    if m is None:
        raise ValueError("Review the complete lambda inference continuation: " + s)
    return m.groups()


def project(src):
    # Match the entire dispatch arm, including its continue, so a similarly
    # named head-check or expected-type checking arm cannot be substituted.
    begin = re.findall(
        r"Term::Lambda \{ domain, body \} => \{\s*(pending\.push\(Pending::LambdaDomain [^;]+;\s*current = Operation::Infer\(\w+\);\s*continue;)\s*\}",
        src,
    )
    if len(begin) != 1:
        raise ValueError("Review the lambda inference dispatch")
    saved, query = match(
        begin[0],
        r"pending\.push\(Pending::LambdaDomain \{ domain(?:: (\w+))?, body \}\);\s*current = Operation::Infer\((\w+)\);\s*continue;",
    )
    stages = re.findall(
        r"Pending::LambdaDomain \{ domain, body \} => \{(.*?)\n                            \}\s*Pending::LambdaBody \{ domain, prefix \} => \{(.*?)\n                            \}\s*Pending::PairFirst",
        src,
        re.DOTALL,
    )
    if len(stages) != 1:
        raise ValueError("Review the two lambda continuations")
    a, b = stages[0]
    inferred, prefix, push, held, body = match(
        a,
        r"inferred_sort\(arena, &context, domain, (\w+), budget\)\?;\s*let prefix = context.bindings.len\(\)(\s*\+\s*1)?;\s*context.bindings.push\((\w+)\);\s*pending.push\(Pending::LambdaBody \{ domain(?:: (\w+))?, prefix \}\);\s*current = Operation::Infer\((\w+)\);\s*break;",
    )
    trim, domain, result = match(
        b,
        r"context.bindings.truncate\((prefix(?: \+ 1)?)\);\s*inferred = arena.insert\(Term::Pi \{\s*domain(?:: (\w+))?,\s*codomain: (\w+),\s*\}\);",
    )
    gate = re.search(
        r"fn inferred_sort\(.*?\) -> Result<Sort, CoreError> \{(.*?)^\}",
        src,
        re.DOTALL | re.MULTILINE,
    )
    if gate is None:
        raise ValueError("Lost inferred_sort")
    match(
        gate.group(1),
        r"let head = weak_head_normalize\(arena, context.signature\(\), inferred, budget\)\?;\s*match arena.get\(head\) \{\s*Term::Sort\(sort\) => Ok\(sort\),\s*_ => Err\(CoreError::NotASort \{\s*term,\s*actual_type: head,\s*\}\),\s*\}",
    )
    if (
        body != "body"
        or saved not in {None, "domain"}
        or held not in {None, "domain"}
        or domain not in {None, "domain", "inferred"}
    ):
        raise ValueError("Review saved lambda frame fields")
    tags = {
        "QUERY_DOMAIN": {"domain": "annotation"}[query],
        "NORMALIZE": {"inferred": "domainResult.inferred", "domain": "annotation"}[
            inferred
        ],
        "PREFIX": "domainResult.locals.length" + (" + 1" if prefix else ""),
        "PUSH": {"domain": "annotation", "inferred": "domainResult.inferred"}[push],
        "PUSH_STATE": {"domain": "annotation", "inferred": "domainResult.inferred"}[
            push
        ],
        "QUERY_BODY": "body",
        "TRUNCATE": {"prefix": "savedDepth", "prefix + 1": "savedDepth+1"}[trim],
        "RETURN_DOMAIN": {
            None: "annotation",
            "domain": "annotation",
            "inferred": "domainResult.inferred",
        }[domain],
        "RETURN_BODY": {"inferred": "bodyResult.inferred", "body": "body"}[result],
    }
    code = (HERE / "Lambda.lean.in").read_text(encoding="utf8")
    for key, value in tags.items():
        code = replace(code, "@@" + key + "@@", value)
    return code


def check(lean, compiler, out, substitution, index_typing, formation_typing):
    original = source_at_pin(compiler)
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(
            map(
                str,
                [
                    out.resolve(),
                    formation_typing.resolve(),
                    index_typing.resolve(),
                    substitution.resolve(),
                ],
            )
        ),
    )
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError("Unexpected Lean")
    audited = {
        "decisions",
        "observed_domain",
        "lambda_of_sorted_domain",
        "lambda_typed",
        "root_sort_cast",
        "literal_sort_cast",
        "Example.nested",
        "Example.nested_typed",
    }

    def run(name, code, expected=None):
        file = out / (name + ".lean")
        file.write_text(code, encoding="utf8")
        flags = ["-o", name + ".olean"] if not expected else []
        p = subprocess.run(
            [lean, "-DwarningAsError=true", *flags, file.name],
            cwd=out,
            env=env,
            capture_output=True,
            encoding="utf8",
            check=False,
        )
        report = p.stdout + p.stderr
        (out / (name + ".log")).write_text(report, encoding="utf8")
        if expected:
            if not p.returncode or not re.search(
                rf"'{re.escape('Omega.FormationLambda.' + expected)}' depends on axioms: \[[^\]]*sorryAx",
                report,
            ):
                raise ValueError(
                    f"Failed to discriminate {name} at {expected}:\n{report}"
                )
        else:
            if p.returncode or "sorryAx" in report:
                raise ValueError(report)
            for theorem in audited:
                ax = re.search(
                    rf"^'Omega\.FormationLambda\.{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]$",
                    report,
                    re.MULTILINE,
                )
                if ax is None or set(ax[1].split(", ")) - {"propext", "Quot.sound"}:
                    raise ValueError(f"Review axioms of {theorem}: {report}")

    run("Lambda", project(original))
    start = original.index("Pending::LambdaDomain { domain, body } => {")
    end = original.index("Pending::PairFirst", start)
    before, frame, after = original[:start], original[start:end], original[end:]
    changes = (
        ("WrongReturnType", "codomain: inferred,", "codomain: body,", "decisions"),
        (
            "KeepBinding",
            "context.bindings.truncate(prefix);",
            "context.bindings.truncate(prefix + 1);",
            "decisions",
        ),
        (
            "WrongScopeDomain",
            "context.bindings.push(domain);",
            "context.bindings.push(inferred);",
            "decisions",
        ),
        (
            "CheckAnnotation",
            "inferred_sort(arena, &context, domain, inferred, budget)?;",
            "inferred_sort(arena, &context, domain, domain, budget)?;",
            "decisions",
        ),
    )
    for name, old, new, failed in changes:
        run(name, project(before + replace(frame, old, new) + after), failed)
    print(
        "Lambda inference regularity, saved operands, and restored context verified; four changes rejected.",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/formation-lambda")
    parser.add_argument("--substitution", type=Path, required=True)
    parser.add_argument("--index-typing", type=Path, required=True)
    parser.add_argument("--formation-typing", type=Path, required=True)
    args = parser.parse_args()
    check(
        args.lean,
        args.compiler,
        args.out,
        args.substitution,
        args.index_typing,
        args.formation_typing,
    )
