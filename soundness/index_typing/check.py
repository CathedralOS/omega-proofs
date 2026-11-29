"""Verify recovery of dependent family index types from a constructor's admitted type."""

import argparse
import os
import re
import subprocess
from pathlib import Path

from soundness.closure.check_rust import compact, exact, unique
from soundness.conversion.check import replace
from soundness.iota.check import ROOT, SOURCE, source
from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent
CONVERSION = SOURCE.replace("inductive.rs", "conversion.rs")
BLOB = "06cc1e6df24b6b85cf3d4898899836bc62d2b107"


def conversion(compiler):
    for args in (
        ["rev-parse", "HEAD:" + CONVERSION],
        ["hash-object", "--path", CONVERSION, CONVERSION],
    ):
        if (
            subprocess.check_output(["git", "-C", compiler, *args], text=True).strip()
            != BLOB
        ):
            raise ValueError("Review the kernel's weak-head normalizer")
    return (compiler / CONVERSION).read_text(encoding="utf-8")


def head(raw):
    focus = unique(raw, r"fn weak_head_focus\(.*?(match node \{.*?)^\}")
    field, slot = unique(
        focus, r"Term::Apply \{ (\w+), \.\. \} => Some\(\(\*(?:\w+), (\d+)\)\)"
    )
    selected = unique(focus, r"Term::Apply \{ \w+, \.\. \} => Some\(\(\*(\w+), \d+\)\)")
    if (field, slot) not in {("function", "0"), ("argument", "1")} or selected != field:
        raise ValueError("Inconsistent application focus")
    loop = unique(
        raw, r"pub fn weak_head_normalize_retaining\(.*?(let mut current = term;.*?)^\}"
    )
    for stmt in (
        "let mut frames = Vec::new();",
        "frames.push((current, slot)); current = child;",
        "while let Some((parent, slot)) = frames.pop()",
        "current = replace_head_focus(arena, parent, slot, current);",
        "return Ok(current);",
    ):
        exact(loop, stmt)
    body = unique(
        loop,
        r"\(Term::Apply \{ argument, \.\. \}, Term::Lambda \{ body, \.\. \}\) => \{\s*budget.consume\(\)\?;\s*current = (substitute\(arena, body, argument\)|argument);\s*continue 'normalize;\s*\}",
    )
    exact(raw, ".checked_sub(1) .ok_or(CoreError::StepCeiling)?")
    exact(raw, "if children[slot] == head { return parent; } children[slot] = head;")
    tags = {
        "DESCEND": "f" if field == "function" else "a",
        "PUSH": "a :: pending" if field == "function" else "f :: pending",
        "BETA": "plug arg body" if body.startswith("substitute(") else "arg",
    }
    code = (HERE / "Head.lean.in").read_text(encoding="utf-8")
    for key, value in tags.items():
        code = replace(code, "@@" + key + "@@", value)
    return code


def cursor(src):
    loops = unique(src, r"let parsed = \(\|\| \{(.*?)parsed_ctors\.push\(parsed\);")
    param, field = unique(
        loops,
        r"for &expected_param in &param_types \{(.*?)// Peel constructor fields,(.*)",
    )
    for block in (param, field):
        exact(
            block,
            "let head = weak_head_normalize(arena, ctx.signature(), current, budget)?;",
        )
        exact(block, "let Term::Pi { domain, codomain } = arena.get(head) else {")
    for stmt in (
        "let mut current = ctor_decl.ty;",
        "infer_sort(arena, &ctx, ctor_decl.ty, budget)?;",
    ):
        exact(loops, stmt)
    for stmt in (
        "let param_sort = infer_sort(arena, &ctx, expected_param, budget)?;",
        "if !same { return Err(CoreError::InductiveParameterMismatch); }",
    ):
        exact(param, stmt)
    exact(
        field,
        """let (_, output_indices) = check_inductive_head(
        arena, ctx.signature(), head, base, num_mutual, Some(target_m), &index_counts,
        level_arity, np, field_types.len(), budget, CoreError::InvalidConstructorReturnType, )?;""",
    )
    cmp = unique(
        param,
        r"let same = convert_retaining\(\s*arena,\s*&ctx,\s*(\w+),\s*(\w+),\s*sort_term,\s*budget,\s*&\|_\| false,\s*\)\?;",
    )

    def update(block):
        return unique(block, r"ctx = ctx.extend\((\w+)\);\s*current = (\w+);")

    pc, pn = update(param)
    fc, fn = update(field)

    def term(name):
        return {
            "expected_param": "expected",
            "domain": "domain",
            "codomain": "codomain",
        }[name]

    tags = {
        "COMPARE": " ".join(map(term, cmp)),
        "PARAM_CTX": term(pc),
        "PARAM_NEXT": term(pn),
        "FIELD_CTX": term(fc),
        "FIELD_NEXT": term(fn),
        "FIELD_ROW": term(unique(field, r"field_types.push\((\w+)\);")),
        "FIELD_CHECK": term(
            unique(
                field, r"let field_sort = infer_sort\(arena, &ctx, (\w+), budget\)\?;"
            )
        ),
    }
    code = (HERE / "Cursor.lean.in").read_text(encoding="utf-8")
    for key, value in tags.items():
        code = replace(code, "@@" + key + "@@", value)
    return code


def selection(src):
    unwind = unique(src, r"fn unwind_app\(.*?(let mut args = Vec::new\(\);.*?)^\}")
    arg, nxt, rev = unique(
        unwind,
        r"args.push\((\w+)\);\s*term = (\w+);\s*\}\s*(args.reverse\(\);)?\s*\(term, args\)",
    )
    check = unique(
        src, r"fn check_inductive_head\(.*?(let \(head, args\) = unwind_app.*?)^\}"
    )
    exact(
        check,
        "if args.len() != num_params + num_indices { return Err(wrong_head_error); }",
    )
    exact(check, "if arena.get(arg_whnf) != Term::Variable(expected_var)")
    exact(check, "let arg_whnf = weak_head_normalize(arena, signature, arg, budget)?;")
    exact(check, "let num_indices = index_counts[matched_m];")
    exact(
        check,
        """for &idx in &indices { if contains_any_inductive(arena, idx, base, num_mutual) {
        return Err(CoreError::NonStrictlyPositiveOccurrence); } } Ok((matched_m, indices))""",
    )
    arith = unique(check, r"let expected_var = (.*?) as u32;")
    tags = {
        "NEXT": {"function": "f", "argument": "a"}[nxt],
        "ARG": {"function": "f", "argument": "a"}[arg],
        "REVERSE": "seen.reverse" if rev else "seen",
        "EXPECTED": {
            "(depth_after_params + (num_params - 1 - p))": "depth+(np-1-p)",
            "(depth_after_params + p)": "depth+p",
        }[arith],
        "TAKE": unique(check, r"for \(p, &arg\) in args\[\.\.(\w+)\]").replace(
            "num_params", "np"
        ),
        "DROP": unique(check, r"let indices = args\[(\w+)\.\.\]").replace(
            "num_params", "np"
        ),
    }
    code = (HERE / "Selection.lean.in").read_text(encoding="utf-8")
    for k, v in tags.items():
        code = replace(code, "@@" + k + "@@", v)
    return code


def child(src):
    path = unique(
        src,
        r"(let field_index = field_types.len\(\);\s*if contains_any_inductive\(arena, domain, base, num_mutual\) \{.*?)field_types.push\(domain\);",
    )
    for stmt in (
        "let field_index = field_types.len();",
        "let mut field_cur = domain;",
        "let mut field_ctx = ctx.clone();",
        "let mut arg_binders = Vec::new();",
        "weak_head_normalize(arena, field_ctx.signature(), field_cur, budget)?;",
        "if contains_any_inductive(arena, arg_dom, base, num_mutual) { return Err(CoreError::NonStrictlyPositiveOccurrence); }",
    ):
        exact(path, stmt)
    dom, ctx, nxt = unique(
        path,
        r"arg_binders.push\((\w+)\);\s*field_ctx = field_ctx.extend\((\w+)\);\s*field_cur = (\w+);",
    )
    depth = unique(path, r"level_arity,\s*np,\s*([^,]+),\s*budget,")
    depth = {
        "field_index + arg_binders.len()": "ordinal+xs.count",
        "field_index": "ordinal",
        "arg_binders.len()": "xs.count",
    }[depth]
    tags = {
        key: {"arg_dom": "domain", "arg_cod": "body"}[value]
        for key, value in (("DOMAIN", dom), ("EXTEND", ctx), ("NEXT", nxt))
    }
    code = (HERE / "Child.lean.in").read_text(encoding="utf-8")
    for tag, value in (tags | {"DEPTH": depth}).items():
        code = replace(code, "@@" + tag + "@@", value)
    return code


def field_sites(src):
    # Complement the operation-level projectors with the successful call
    # sequence. The primitive checks themselves are modeled by FieldCall.
    path = unique(src, r"(let field_sort = infer_sort.*?field_types.push\(domain\);)")
    stages = [
        "let field_sort = infer_sort(arena, &ctx, domain, budget)?;",
        "if !level_leq(&field_sort.level(), target_level) { return Err(CoreError::InductiveUniverseViolation); }",
        "let field_index = field_types.len();",
        "if contains_any_inductive(arena, domain, base, num_mutual)",
        "let mut field_cur = domain;",
        "weak_head_normalize(arena, field_ctx.signature(), field_cur, budget)?;",
        "if contains_any_inductive(arena, arg_dom, base, num_mutual)",
        "arg_binders.push(arg_dom);",
        """let (rec_m, index_args) = check_inductive_head(arena, field_ctx.signature(), fh,
           base, num_mutual, None, &index_counts, level_arity, np,
           field_index + arg_binders.len(), budget, CoreError::NonStrictlyPositiveOccurrence, )?;""",
        "if !level_leq(&inductive_levels[rec_m], target_level) { return Err(CoreError::InductiveUniverseViolation); }",
        "recursive_fields.push(RecursiveFieldSpec { field_index, target_inductive: rec_m, arg_binders, index_args, });",
        "field_types.push(domain);",
    ]
    path = compact(path)
    for stage in stages:
        exact(path, stage)
        path = path.split(compact(stage), 1)[1]


# Each theorem must appear in the kernel report. A leading '+' denotes
# propext together with Quot.sound.
REPORTS = {
    "Spine": "Cast.apply Cast.symm invert_app invert_spine split_spine index_argument Steps.split Example.ambient_well_formed Example.converted_family_application Example.second_index Example.distinct_domains_and_result",
    "Preservation": "root_deterministic pi_terminal reaches_pi pi_injective lambda_origin lambda_pi +wh_preservation +wh_steps_preservation +spine_preservation wh_deterministic",
    "Pierce": "Cast.root_eq cast_pi_injective",
    "Declared": "+decoded_variable_steps +converted_boundary_example converted_boundary_wrong_domain invert_variable variable_steps align_next recover_prefix +declared_split declared_index recover_exposures",
    "Components": "Domains.family_layers Domains.transport +minor_components +child_components Example.matching_dependent_domains",
    "Head": "focus_term contract_step +budget_and_steps +normalized_typed",
    "Context": "pi_parts +rename_cast +replace_binding",
    "ParamAgreement": "+prefix_parameter +prefix_prior +Example.under_application +Beta.rename +substitute_congr +run_compatible +index_domain_agreement +typed_canonical_index",
    "Cursor": "+Row.scope_counts +cursor_budget_typed +cursor_typed Row.end_sorted Row.end_formed",
    "Selection": "+uniforms_trace +selection_trace +Facts.parameter_runs +parsed_selection +parsed_canonical_index unwind_focus +uniforms_exact +selection_exact +parsed_index",
    "FamilyExposure": "typed_root +sorted_exposure exposed_prefix +checked_layer +recover_observed +parsed_observed_index +observed_index +Example.second_hidden_layer +Example.sorted_head_without_cast",
    "ParserExample": "+recovered_second_index +shared_budget_trace +canonical_second_index signature_formed wrong_uniform_refused exhausted_uniform_refused wrong_index_domain_refused selected_index_has_no_wrong_type",
    "Child": "field_sorted +peel_sorted +child_parameters field_call +field_position +recursive_index",
    "FieldCall": "+child_stages +field_stages field_continuation +recursive_field Example.three_units_suffice Example.two_units_exhausted Example.disallowed_member_refused Example.prohibited_index_refused",
    "ChildExample": "signature_formed +recursive_second_index missing_prior_field_refused missing_local_binders_refused selecting_previous_field_fails",
}


def check(
    lean,
    compiler,
    out,
    substitution,
    telescope,
    formation,
    assembly,
    hypothesis,
    family,
):
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"Expected Lean {LEAN_COMMIT}")
    src = source(compiler)
    conv = conversion(compiler)
    field_sites(src)
    out.mkdir(parents=True, exist_ok=True)
    deps = [out, substitution, telescope, formation, assembly, hypothesis, family]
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
        prefix = "Omega.IndexTyping."
        if failure:
            missing = rf"'{re.escape(prefix + failure)}' depends on axioms: \[[^\]]*\bsorryAx\b"
            if not result.returncode or not re.search(missing, report):
                raise RuntimeError(
                    f"Expected {name} to invalidate {failure}:\n{report}"
                )
            return
        namespace = prefix if name in {"Spine", "Pierce"} else prefix + name + "."
        expected = []
        for token in REPORTS[name].split():
            ax = "propext, Quot.sound" if token.startswith("+") else "propext"
            expected.append(
                f"'{namespace + token.lstrip('+')}' depends on axioms: [{ax}]"
            )
        if result.returncode or report.splitlines() != expected:
            raise RuntimeError(f"Failed to certify {name}:\n{report}")

    generated = {
        "Head": head(conv),
        "Cursor": cursor(src),
        "Selection": selection(src),
        "Child": child(src),
    }
    for name in REPORTS:
        code = (
            generated[name]
            if name in generated
            else (HERE / (name + ".lean")).read_text(encoding="utf-8")
        )
        run(name, code)

    controls = [
        (
            "ReturnBetaArgument",
            head,
            conv,
            "current = substitute(arena, body, argument);",
            "current = argument;",
            "Head.contract_step",
        ),
        (
            "UseConstructorDomain",
            cursor,
            src[src.index("let parsed = (||") :],
            "ctx = ctx.extend(expected_param);",
            "ctx = ctx.extend(domain);",
            "Cursor.cursor_budget_typed",
        ),
        (
            "ReverseApplicationOrder",
            selection,
            src,
            "args.reverse();",
            "",
            "Selection.unwind_focus",
        ),
        (
            "RetainSharedArguments",
            selection,
            src,
            "let indices = args[num_params..].to_vec();",
            "let indices = args[0..].to_vec();",
            "Selection.selection_exact",
        ),
        (
            "UseForwardParameterOrder",
            selection,
            src,
            "(depth_after_params + (num_params - 1 - p)) as u32",
            "(depth_after_params + p) as u32",
            "Selection.uniforms_exact",
        ),
        (
            "IgnoreChildBinders",
            child,
            src,
            "field_index + arg_binders.len(),",
            "field_index,",
            "Child.child_parameters",
        ),
    ]
    for name, project, original, old, new, theorem in controls:
        run(name, project(replace(original, old, new)), theorem)
    print(
        f"Verified dependent index typing and rejected {len(controls)} changes to the checker projection.",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out/index-typing")
    for flag, directory in (
        ("substitution", "term-substitution"),
        ("telescope", "telescope"),
        ("formation", "iota-formation"),
        ("assembly", "iota"),
        ("hypothesis", "iota-hypothesis"),
        ("family", "iota-family-type"),
    ):
        parser.add_argument("--" + flag, type=Path, default=ROOT / ".out" / directory)
    args = parser.parse_args()
    check(
        args.lean,
        args.compiler,
        args.out,
        args.substitution,
        args.telescope,
        args.formation,
        args.assembly,
        args.hypothesis,
        args.family,
    )
