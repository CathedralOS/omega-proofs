"""Verify the two production paths that infer a dependent application's result type."""

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
from soundness.verus_run import verify_case

TYPING = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/typing.rs"
BLOB = "99ef6a0c808e3b5e069b835c683835b50e700ef7"
VERSION = "0.2026.11.22.1ce6a59"


def one(source, pattern):
    found = re.findall(pattern, source, re.MULTILINE | re.DOTALL)
    if len(found) != 1:
        raise ValueError(f"Expected one match for {pattern}, got {len(found)}")
    return found[0]


def change(source, before, after):
    if source.count(before) != 1:
        raise ValueError(f"Expected one occurrence of {before!r}")
    return source.replace(before, after)


def arm(source, pattern):
    return one(source, r"^( +)" + pattern + r" => \{\n(.*?)^\1\}")[1]


def generate(source):
    one(
        source,
        r"\| Term::Apply \{ \.\. \}[^=]*=> judgments::infer\(arena, context, term, budget\)",
    )
    one(
        source,
        r"drive\(arena, context, Operation::Infer\(term\), budget\).map\(JudgmentValue::require_inferred\)",
    )
    one(
        source,
        r"Operation::Infer\(term\) => JudgmentValue::Inferred\(match arena.get\(term\)",
    )
    one(
        source,
        r"Some\(Pending::Compared\(conclusion\)\) => \{\s*let equal = value.require_converted\(\);\s*match conclusion",
    )
    one(
        source,
        r"Some\(frame\) => \{\s*let mut inferred = value.require_inferred\(\);\s*match frame",
    )
    one(source, r"None => return Ok\(value\)")
    inferred_sort = one(
        source, r"^fn inferred_sort\(.*?-> Result<Sort, CoreError> (\{.*?^\})"
    )
    ordinary = one(
        source, r"pub\(super\) fn ordinary\(.*?-> Self (\{.*?^            \})"
    )
    ordinary = change(ordinary, "&expand_all", "false")
    entry = arm(source, r"Term::Apply \{ function, argument \}").replace(
        "continue;", ""
    )
    function = arm(source, r"Pending::ApplyFunction \{ function, argument \}")
    argument = arm(
        source, r"Pending::ApplyArgument \{\s*domain,\s*codomain,\s*argument,\s*\}"
    ).replace("break;", "")
    domain = arm(
        source,
        r"Pending::ApplyDomain \{\s*domain,\s*codomain,\s*argument,\s*argument_type,\s*\}",
    ).replace("break;", "")
    domain = change(domain, "comparison::Query", "Query")
    compared = arm(
        source,
        r"Compared::Argument \{\s*domain,\s*codomain,\s*argument,\s*argument_type,\s*\}",
    )
    pair = arm(source, r"Some\(Pending::ApplyPair \{ argument, codomain \}\)")
    finish = """
        let out=value.require_inferred();
        proof {
            assert(inferred_child(context.scope,f,function_type) && whnf(context.scope,function_type,head)
                && node(head)==(Term::Pi{domain:source_domain,codomain:source_codomain}));
            assert(typed(context.scope,meaning(a),meaning(source_domain)));
            assert(application_rule(context.scope,f,a,source_domain,source_codomain,out));
            assert(by_application(context.scope,f,a,out));
        }
        return Ok(out);
    """
    function = change(
        function,
        "if matches!",
        "let ghost source_domain=domain; let ghost source_codomain=codomain;\nif matches!",
    )
    switch = "break;\n                                } else {"
    function = change(
        function,
        switch,
        """
        let value=child(context.scope,current)?;
        let Pending::ApplyPair{argument,codomain}=pending.frame else {unreachable!()};
    """
        + change(
            pair,
            "value = JudgmentValue::Inferred",
            "let value = JudgmentValue::Inferred",
        )
        + finish
        + "} else {",
    )
    function = change(function, "break;", "")
    tags = {
        "INFERRED_SORT": inferred_sort,
        "ORDINARY": ordinary,
        "ENTRY": entry,
        "FUNCTION": function,
        "ARGUMENT": argument,
        "DOMAIN": domain,
        "COMPARED": change(compared, "value =", "let value ="),
        "RETURN": finish,
    }
    text = (HERE / "Application.rs.in").read_text(encoding="utf-8")
    for key, body in tags.items():
        text = change(text, "@@" + key + "@@", body)
    return text


def check(verus, compiler, out):
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    rev = (ROOT / "omega-revision").read_text().strip()
    if (
        git("rev-parse", "HEAD") != rev
        or git("rev-parse", rev + ":" + TYPING) != BLOB
        or git("hash-object", "--path", TYPING, TYPING) != BLOB
    ):
        raise ValueError("Unexpected Omega revision or typing.rs")
    if VERSION not in subprocess.check_output([verus, "--version"], text=True):
        raise ValueError("Unexpected Verus version")
    source = (compiler / TYPING).read_text(encoding="utf-8")
    verify_case(verus, out, "application", generate(source))
    # Perturb the original text inside just one production arm. In particular
    # the two branches have independent calls to substitute.
    controls = [
        (
            "infer_wrong_function",
            "Term::Apply { function, argument } =>",
            "Operation::Infer(function)",
            "Operation::Infer(argument)",
        ),
        (
            "normalize_argument",
            "Pending::ApplyFunction { function, argument } =>",
            "                                    inferred,",
            "                                    argument,",
        ),
        (
            "wrong_pair_domain",
            "Pending::ApplyFunction { function, argument } =>",
            "expected: domain",
            "expected: codomain",
        ),
        (
            "wrong_pair_term",
            "Pending::ApplyFunction { function, argument } =>",
            "term: argument",
            "term: domain",
        ),
        (
            "wrong_pair_codomain",
            "Some(Pending::ApplyPair { argument, codomain }) =>",
            "substitute(arena, codomain, argument)",
            "substitute(arena, argument, argument)",
        ),
        (
            "wrong_pair_substitution_argument",
            "Some(Pending::ApplyPair { argument, codomain }) =>",
            "substitute(arena, codomain, argument)",
            "substitute(arena, codomain, codomain)",
        ),
        (
            "infer_wrong_argument",
            "Pending::ApplyFunction { function, argument } =>",
            "current = Operation::Infer(argument)",
            "current = Operation::Infer(function)",
        ),
        (
            "infer_wrong_domain",
            "Pending::ApplyArgument {\n",
            "Operation::Infer(domain)",
            "Operation::Infer(argument)",
        ),
        (
            "compare_wrong_domain",
            "Pending::ApplyDomain {\n",
            "Query::ordinary(argument_type, domain, shared_type)",
            "Query::ordinary(argument_type, codomain, shared_type)",
        ),
        (
            "compare_wrong_argument_type",
            "Pending::ApplyDomain {\n",
            "Query::ordinary(argument_type, domain, shared_type)",
            "Query::ordinary(domain, domain, shared_type)",
        ),
        (
            "compare_wrong_universe",
            "Pending::ApplyDomain {\n",
            "Query::ordinary(argument_type, domain, shared_type)",
            "Query::ordinary(argument_type, domain, argument_type)",
        ),
        (
            "accept_unequal",
            "Compared::Argument {\n",
            "if !equal {",
            "if !equal && false {",
        ),
        (
            "wrong_ordinary_codomain",
            "Compared::Argument {\n",
            "substitute(arena, codomain, argument)",
            "substitute(arena, domain, argument)",
        ),
        (
            "wrong_ordinary_substitution_argument",
            "Compared::Argument {\n",
            "substitute(arena, codomain, argument)",
            "substitute(arena, codomain, argument_type)",
        ),
    ]
    for label, start, before, after in controls:
        anchor = source.index(start)
        pos = source.index(before, anchor)
        mutated = source[:pos] + after + source[pos + len(before) :]
        verify_case(verus, out, label, generate(mutated), "assertion failed")
    cases = [
        "dependent_pair_arguments_reenter_inference_on_the_default_stack",
        "long_application_spine_consumes_arguments_in_order",
    ]
    for case in cases:
        proc = subprocess.run(
            ["mbx", "test", "--locked", "-p", "mathematical-kernel", "--lib", case],
            cwd=compiler,
            check=False,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
        )
        report = proc.stdout + proc.stderr
        (out / (case + ".log")).write_text(report, encoding="utf-8")
        if (
            proc.returncode
            or f"::{case} ... ok" not in report
            or "1 passed; 0 failed" not in report
        ):
            raise RuntimeError(report)
    # The client must link the same checkout as the projection and kernel tests.
    manifest = out.resolve() / "Cargo.toml"
    kernel_rel = Path(TYPING).parent
    kernel = (compiler.resolve() / kernel_rel).as_posix()
    source_manifest = (HERE / "Cargo.toml").read_text(encoding="utf-8")
    manifest.write_text(
        change(
            source_manifest,
            json.dumps("../../.omega/" + kernel_rel.as_posix()),
            json.dumps(kernel),
        ),
        encoding="utf-8",
    )
    (out / "src").mkdir(exist_ok=True)
    shutil.copyfile(HERE / "src/main.rs", out / "src/main.rs")
    shutil.copyfile(HERE / "Cargo.lock", out / "Cargo.lock")
    client = subprocess.run(
        [
            "mbx",
            "run",
            "--locked",
            "--manifest-path",
            manifest,
            "--target-dir",
            ROOT / "receiver/target",
        ],
        cwd=ROOT,
        check=False,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
    )
    (out / "public_application.log").write_text(
        client.stdout + client.stderr, encoding="utf-8"
    )
    if (
        client.returncode
        or "refused all three invalid applications." not in client.stdout
    ):
        raise RuntimeError(client.stdout + client.stderr)
    print(
        f"Dependent application passed Verus, {len(controls)} source controls, {len(cases)} kernel tests and the public application client. Evidence: {out}",
        flush=True,
    )


if __name__ == "__main__":
    cached = ROOT / "soundness/levels/target/verus-release/verus-x86-win/verus.exe"
    check(
        os.getenv("VERUS") or (str(cached) if cached.exists() else "verus"),
        ROOT / ".omega",
        ROOT / ".out/application",
    )
