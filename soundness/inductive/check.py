"""Verify mutual-constant occurrence and the native inductive field acceptance rule."""

import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
from soundness.closure.check_rust import enum_cases, exact, unique, whole_body
from soundness.verus_run import verify_case

RUST = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/inductive.rs"
BLOB = "177445a1803275878c50431b3b83aeb53864743c"
TERM = RUST.replace("inductive.rs", "term.rs")
TERM_BLOB = "7e6eba1ae313e134feae22aefa0662d68a3526f0"


def replace(text, left, right):
    if text.count(left) != 1:
        raise ValueError(f"Expected one occurrence of {left!r}")
    return text.replace(left, right)


def template(filename, tags):
    text = (HERE / filename).read_text(encoding="utf-8")
    for key, value in tags.items():
        text = replace(text, "@@" + key + "@@", value)
    return text


def occurrence_parts(src):
    exact(src, "fn contains_any_inductive(arena: &TermArena, root: TermHandle, base: u32, num_mutual: u32) -> bool {")
    body = unique(src, r"fn contains_any_inductive\(.*?-> bool \{(.*?)^\}")
    start, seen, condition, extend = unique(
        body,
        r"^\s*(let end = .*?;\s*let mut pending = .*?;\s*let mut seen = .*?;)\s*while let Some\(term\) = pending.pop\(\) \{\s*(if !seen.insert\(term\) \{\s*continue;\s*\})\s*let node = arena.node\(term\);\s*if let Term::Constant \{ declaration, \.\. \} = node \{\s*if (.*?) \{\s*return true;\s*\}\s*\} else \{\s*(.*?)\s*\}\s*\}\s*false\s*$",
    )
    del seen
    if extend == "pending.extend(node.subterms().iter().map(|(child, _)| child));":
        extend = "append_children(&mut pending,term);"
    elif extend == "pending.clear();":
        extend = "pending.clear();"
    else:
        raise ValueError(f"Unrecognized child traversal: {extend}")
    return {"START": start, "RANGE": condition, "CHILDREN": extend}


def occurrence(src):
    parts = occurrence_parts(src)
    parts["RANGE"] = parts["RANGE"].replace("*declaration", "declaration")
    return template("Occurrence.rs.in", parts)


def fields(src):
    app = unique(
        src, r"fn unwind_app\(.*?-> \(TermHandle, Vec<TermHandle>\) \{(.*?)^\}"
    )
    step, reverse = unique(
        app,
        r"^\s*let mut args = Vec::new\(\);\s*while let Term::Apply \{ function, argument \} = arena.get\(term\) \{(.*?)^    \}\s*(.*?)\s*\(term, args\)\s*$",
    )
    reverse = reverse.replace("args.reverse();", "reverse(&mut args);")
    levels = unique(src, r"fn levels_match_identity\(.*?-> bool \{(.*?)^\}")
    whole_body(
        levels,
        "levels.len() == arity as usize && levels.iter().enumerate().all(|(i, level)| levels_equal(level, &Level::Parameter(i as u32)))",
    )
    body = unique(
        src,
        r"fn check_inductive_head\(.*?-> Result<\(usize, Vec<TermHandle>\), CoreError> \{(.*?)^\}",
    )
    start, param, index_values, index_check, returned = unique(
        body,
        r"^(.*?)\s*for \(p, &arg\) in args\[\.\.num_params\].iter\(\).enumerate\(\) \{(.*?)^    \}\s*(let indices = .*?;)\s*for &idx in &indices \{(.*?)^    \}\s*(Ok\(.*?\))\s*$",
    )
    start = start.replace("Term::", "Form::")
    expected_gate = unique(
        start,
        r"if let Some\(expected\) = expected_target\s*&& (.*?)\s*\{\s*return Err\(wrong_head_error\);",
    )
    start = re.sub(
        r"if let Some\(expected\) = expected_target\s*&& .*?\s*\{",
        lambda _: (
            "if matches!(expected_target, Some(expected) if " + expected_gate + ") {"
        ),
        start,
        count=1,
        flags=re.DOTALL,
    )
    param = replace(
        param,
        "arena.get(arg_whnf) != Term::Variable(expected_var)",
        "!matches!(arena.get(arg_whnf), Form::Variable(k) if k==expected_var)",
    )
    index_values = replace(
        index_values,
        "args[num_params..].to_vec()",
        "copy_slice(args.as_slice().split_at(num_params).1)",
    )
    # This is the complete recursive-field branch inside the constructor-field loop.
    classifier = unique(
        src,
        r"// Mutual strict positivity check.\s*let field_index = [^;]+;(.*?)\s*field_types.push\(domain\);",
    )
    opening, peel, descend, accept = unique(
        classifier,
        r"^(.*?let mut field_cur = domain;)\s*loop \{\s*(let fh =.*?if let Term::Pi \{.*?\} = arena.get\(fh\)\s*\{.*?return Err\(CoreError::NonStrictlyPositiveOccurrence\);\s*\})\s*(arg_binders.push.*?field_cur = \w+;)\s*\} else \{(.*?)\s*break;\s*\}\s*\}\s*\}\s*$",
    )
    peel = peel.replace("Term::Pi", "Form::Pi")
    accept = replace(accept, "&index_counts,", "index_counts,")
    program = template(
        "Fields.rs.in",
        {
            "SPINE_STEP": step,
            "REVERSE": reverse,
            "HEAD_START": start,
            "PARAMETER": param,
            "INDICES": index_values,
            "INDEX_CHECK": index_check,
            "HEAD_RETURN": returned,
            "FIELD_START": opening,
            "PEEL": peel,
            "DESCEND": descend,
            "ACCEPT": accept,
            "FIELD_INDEX": unique(
                src, r"// Mutual strict positivity check.\s*(let field_index = .*?;)"
            ),
            "FIELD_ADVANCE": unique(
                src,
                r"(field_types.push\(\w+\);)\s*ctx = ctx.extend\(domain\);\s*current = codomain;",
            ),
        },
    )
    return occurrence(src).rstrip()[:-1] + program + "\n}\n"


def block_calls(src):
    block = unique(
        src,
        r"pub\(crate\) fn check_inductive_block\(.*?-> Result<usize, SignatureCheckError> \{(.*?)^\}",
    )
    for fragment in [
        "for c in 0..nc { let ctor_pos = position + nm + c; let ctor_decl = &declarations[ctor_pos];",
        "let target_m = (inductive - base) as usize; let target_level = &inductive_levels[target_m];",
        "let mut field_types = Vec::new(); let mut recursive_fields = Vec::new(); loop { let head = weak_head_normalize(arena, ctx.signature(), current, budget)?; let Term::Pi { domain, codomain } = arena.get(head) else {",
        "return Ok(ParsedConstructor { target_inductive: target_m, field_types, recursive_fields, output_indices, });",
        "let (_, output_indices) = check_inductive_head(arena, ctx.signature(), head, base, num_mutual, Some(target_m), &index_counts, level_arity, np, field_types.len(), budget, CoreError::InvalidConstructorReturnType, )?;",
        "let field_sort = infer_sort(arena, &ctx, domain, budget)?; if !level_leq(&field_sort.level(), target_level) { return Err(CoreError::InductiveUniverseViolation); }",
        "let field_index = field_types.len(); if contains_any_inductive(arena, domain, base, num_mutual) {",
        "field_types.push(domain); ctx = ctx.extend(domain); current = codomain;",
        "declaration: ctor_pos, error, })?; parsed_ctors.push(parsed);",
        "rules.push(RecursorRule { recursive_fields: parsed.recursive_fields, });",
    ]:
        exact(block, fragment)


def term_children(src):
    enum = unique(src, r"^(pub enum Term \{.*?^\})").replace("#[default]", "")
    layout = unique(src, r"^term_layout! \{(.*?)^\}")
    fields = {
        name: [v.strip().split(":")[0] for v in body.split(",")]
        for name, body in re.findall(r"(\w+)\s*\{([^}]+)\}", layout)
    }
    actual = {name: args for name, args in fields.items() if args}
    expected = {
        name: [k for k, t in entries if t == "TermHandle"]
        for name, _, entries, _ in enum_cases(enum)
    }
    if {name: args for name, args in expected.items() if args} != actual:
        raise ValueError("term-layout children differ from declared handle fields")
    exact(
        src,
        "$(Term::$variant { $($field),* } => slots.extend([$((*$field, $binders)),*]),)+",
    )
    exact(
        src,
        "for (handle, binders) in children { self.slots[self.count] = Some((handle, binders)); self.count += 1; }",
    )
    exact(
        src,
        'self.slots[..self.count].iter().map(|slot| slot.expect("one initialized term slot"))',
    )


def check(verus, compiler, out):
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    rev = (ROOT / "omega-revision").read_text().strip()
    if git("rev-parse", "HEAD") != rev or any(
        git("rev-parse", rev + ":" + path) != blob
        or git("hash-object", "--path", path, path) != blob
        for path, blob in [(RUST, BLOB), (TERM, TERM_BLOB)]
    ):
        raise ValueError("Unexpected Omega revision or inductive.rs")
    if "0.2026.11.22.1ce6a59" not in subprocess.check_output(
        [verus, "--version"], text=True
    ):
        raise ValueError("Unexpected Verus version")
    src = (compiler / RUST).read_text(encoding="utf-8")
    term = (compiler / TERM).read_text(encoding="utf-8")
    term_children(term)
    block_calls(src)
    verify_case(verus, out, "fields", fields(src))
    controls = [
        (
            "exclude_first_mutual",
            "*declaration >= base && *declaration < end",
            "*declaration > base && *declaration < end",
        ),
        (
            "include_next_block",
            "*declaration >= base && *declaration < end",
            "*declaration >= base && *declaration <= end",
        ),
        (
            "skip_children",
            "pending.extend(node.subterms().iter().map(|(child, _)| child));",
            "pending.clear();",
        ),
        ("reverse_application_arguments", "args.reverse();", "() ;"),
        (
            "accept_wrong_levels",
            "|| !levels_match_identity(&levels, level_arity)",
            "|| false && !levels_match_identity(&levels, level_arity)",
        ),
        (
            "ignore_requested_family",
            "&& matched_m != expected",
            "&& false && matched_m != expected",
        ),
        (
            "wrong_parameter_depth",
            "(depth_after_params + (num_params - 1 - p)) as u32",
            "(num_params - 1 - p) as u32",
        ),
        (
            "allow_occurrence_in_index",
            "if contains_any_inductive(arena, idx, base, num_mutual)",
            "if false && contains_any_inductive(arena, idx, base, num_mutual)",
        ),
        (
            "skip_recursive_field",
            "if contains_any_inductive(arena, domain, base, num_mutual) {\n                    let mut arg_binders",
            "if false && contains_any_inductive(arena, domain, base, num_mutual) {\n                    let mut arg_binders",
        ),
        (
            "allow_negative_argument",
            "if contains_any_inductive(arena, arg_dom, base, num_mutual)",
            "if false && contains_any_inductive(arena, arg_dom, base, num_mutual)",
        ),
        (
            "record_codomain_as_input",
            "arg_binders.push(arg_dom);\n                            field_ctx",
            "arg_binders.push(arg_cod);\n                            field_ctx",
        ),
        (
            "omit_child_universe_bound",
            "if !level_leq(&inductive_levels[rec_m], target_level)",
            "if false && !level_leq(&inductive_levels[rec_m], target_level)",
        ),
        (
            "record_parent_instead_of_child",
            "target_inductive: rec_m,\n                                arg_binders",
            "target_inductive: 0,\n                                arg_binders",
        ),
        (
            "wrong_field_ordinal",
            "field_index,\n                                target_inductive: rec_m",
            "field_index: 0,\n                                target_inductive: rec_m",
        ),
        (
            "forget_child_indices",
            "                                arg_binders,\n                                index_args,",
            "                                arg_binders,\n                                index_args: Vec::new(),",
        ),
        (
            "overwrite_field_ordinal",
            "// Mutual strict positivity check.\n                let field_index = field_types.len();",
            "// Mutual strict positivity check.\n                let field_index = 0;",
        ),
    ]
    diagnostics = {
        "reverse_application_arguments": "postcondition not satisfied",
        "accept_wrong_levels": "postcondition not satisfied",
        "ignore_requested_family": "postcondition not satisfied",
        "wrong_parameter_depth": "invariant not satisfied at end of loop body",
        "allow_occurrence_in_index": "invariant not satisfied at end of loop body",
        "skip_recursive_field": "postcondition not satisfied",
    }
    for label, before, after in controls:
        code = fields(replace(src, before, after))
        if label != "overwrite_field_ordinal":
            # The other controls change the occurrence walk or one field's
            # classification. Verify the affected theorems in isolation.
            code = code.split("spec fn records_for(", 1)[0] + "\n}\n"
        verify_case(
            verus,
            out,
            label,
            code,
            diagnostics.get(label, "assertion failed"),
        )
    cases = [
        ("native_inductives", "negative_strict_positivity_and_soundness_rejections"),
        ("mutual_inductives", "probe_0_mutual_soundness_negative_tests"),
        ("mutual_inductives", "probe_1_mutual_expr_stmt"),
    ]
    for target, case in cases:
        p = subprocess.run(
            [
                "mbx",
                "test",
                "--locked",
                "-p",
                "mathematical-kernel",
                "--test",
                target,
                case,
            ],
            cwd=compiler,
            check=False,
            capture_output=True,
            text=True,
            stdin=subprocess.DEVNULL,
        )
        report = p.stdout + p.stderr
        (out / (case + ".log")).write_text(report, encoding="utf-8")
        if (
            p.returncode
            or f"test {case} ... ok" not in report
            or "1 passed; 0 failed" not in report
        ):
            raise RuntimeError(report)
    print(
        f"Inductive field positivity passed Verus, {len(controls)} source controls and {len(cases)} kernel tests. Evidence: {out}",
        flush=True,
    )


if __name__ == "__main__":
    exe = ROOT / "soundness/levels/target/verus-release/verus-x86-win/verus.exe"
    check(
        os.getenv("VERUS") or (str(exe) if exe.exists() else "verus"),
        ROOT / ".omega",
        ROOT / ".out/inductive",
    )
