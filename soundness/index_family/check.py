"""Check the family roster produced by the first two phases of inductive admission."""

import argparse
import re
import subprocess
from pathlib import Path

from soundness.closure.check_rust import VERUS, unique
from soundness.inductive.check import TERM_BLOB, replace
from soundness.iota_hypothesis.check import ROOT, RUST, source_at
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def project(src):
    block = unique(
        src,
        r"pub\(crate\) fn check_inductive_block\(.*?Result<usize, SignatureCheckError> "
        r"\{(.*?)// 3\. Validate each constructor",
    )
    sizes = unique(block, r"(let level_arity = .*?let np = .*?;)")
    rows, rest = unique(
        block,
        r"// 1\.[^\n]*\n\s*(let mut param_types:.*?)\s*for m in 0\.\.nm \{\s*(.*)",
    )
    at_member = (
        r"\.map_err\(\|error\| SignatureCheckError \{\s*"
        r"declaration: ind_pos,\s*error,\s*\}\)\?;"
    )
    header, peel, compare, publish, counts, push = unique(
        rest,
        r"^(let ind_pos = .*?)\s*let \(params_m, index_types_m, level_m\) = "
        r"\(\|\| \{(.*?)\}\)\(\)\s*"
        + at_member
        + r"\s*(if m == 0 \{.*?\n        \})\s*(all_index_types\..*?;)\s*\}\s*"
        r"(let index_counts: .*?;)\s*// 2\.[^\n]*\n\s*for m in 0\.\.nm \{(.*?)\}\s*$",
    )
    init, read, pi, sort, split, ret, reject = unique(
        peel,
        r"^\s*(let mut ctx = .*?)\s*loop \{\s*(let head = .*?match arena.get\(head\) \{)\s*"
        r"Term::Pi \{ domain, codomain \} => \{(.*?)\}\s*(Term::Sort\(Sort::\w+\(level\)\)) "
        r"=> \{\s*(if .*?;\s*\}\s*let index_types = .*?;)\s*"
        r"(return Ok\(.*?;)\s*\}\s*(_ => .*?,)\s*\}\s*\}\s*$",
    )
    first_test, first, ctx, cmp = unique(
        compare,
        r"^(if m == 0 \{)(.*?)\} else \{\s*//[^\n]*\n\s*\(\|\| \{\s*(let mut ctx =\s*.*?;)\s*"
        r"for \(&expected_param, &actual_param\) in param_types.iter\(\).zip\(params_m.iter\(\)\) "
        r"\{(.*?)\}\s*Ok::<_, CoreError>\(\(\)\)\s*\}\)\(\)\s*"
        + at_member
        + r"\s*\}\s*$",
    )
    count_fn = unique(
        counts,
        r"^let index_counts: Vec<usize> = all_index_types\.iter\(\)\.map\((Vec::len|\|_\| 0)\)\.collect\(\);$",
    )
    count = {"Vec::len": "all_index_types[j].len()", "|_| 0": "0"}[count_fn]
    header = re.sub(
        r"SignatureCheckError \{\s*declaration: ind_pos,\s*error: CoreError::InvalidInductiveDeclaration,\s*\}",
        "CoreError::InvalidInductiveDeclaration",
        header,
    )
    header = header.replace(
        "inductive_decl.kind != expected_kind",
        "!same_kind(inductive_decl.kind, expected_kind)",
    )
    cmp = (
        cmp.replace(
            "arena.insert(Term::Sort(param_sort))", "insert_sort(arena,param_sort)"
        )
        .replace("&|_| false", "false")
        .replace("&|_| true", "true")
    )
    code = (HERE / "Family.rs.in").read_text(encoding="utf8")
    for name, value in {
        "CONTEXT": (HERE.parent / "iota_parsing/Context.rs.in").read_text()
        + unique(
            (HERE.parent / "iota_parsing/Block.rs.in").read_text(),
            r"(impl Sig \{.*?^\})",
        ),
        "SIZES": sizes,
        "EMPTY": rows.replace("TermHandle", "H"),
        "HEADER": header,
        "READ": read,
        "PI": pi,
        "SORT": sort,
        "PARTITION": split,
        "RETURN": ret,
        "REJECT": reject,
        "COMPARE_CTX": ctx.replace("signature.clone()", "signature"),
        "START_PEEL": init.replace("signature.clone()", "signature"),
        "COMPARE": cmp,
        "IF_FIRST": first_test,
        "FIRST": first,
        "PUBLISH": publish,
        "COUNT": count,
        "APPEND": push,
    }.items():
        code = replace(code, "@@" + name + "@@", value)
    return code


def check(verus, compiler, out):
    raw = source_at(compiler)
    if VERUS not in subprocess.check_output([verus, "--version"], text=True):
        raise ValueError("Unexpected Verus version")
    for name, blob in (
        ("term.rs", TERM_BLOB),
        ("typing.rs", "2d3033af1165a8de3eb9eae58c91b1d8c476c823"),
        ("signature.rs", "3e79e7eb1e5c432b467c3dc456dc9bc4522cc1a1"),
    ):
        path = RUST.replace("inductive.rs", name)
        if (
            subprocess.check_output(
                ["git", "-C", compiler, "hash-object", "--path", path, path], text=True
            ).strip()
            != blob
        ):
            raise ValueError(f"Review {name} before reusing the context projection")
    verify_case(verus, out, "families", project(raw))
    before, rest = raw.split("// 1. Validate all", 1)
    section, after = rest.split("// 3. Validate each constructor", 1)
    for name, old, new, obligation in CONTROLS:
        mutant = (
            before
            + "// 1. Validate all"
            + replace(section, old, new)
            + "// 3. Validate each constructor"
            + after
        )
        verify_case(verus, out, name, project(mutant), obligation)
    print(f"Verified ordered family admission and rejected {len(CONTROLS)} controls.")


CONTROLS = (
    (
        "empty_signature",
        "let mut ctx = Context::with_level_arity(level_arity).with_signature(signature.clone());",
        "let mut ctx = Context::with_level_arity(level_arity);",
        "ctx.sg==signature",
    ),
    (
        "wrong_declaration_sort",
        "infer_sort(arena, &ctx, inductive_decl.ty, budget)?;",
        "infer_sort(arena, &ctx, 0, budget)?;",
        "sorted(signature,level_arity,Seq::empty(),inductive_decl.ty)",
    ),
    (
        "different_telescope_root",
        "let mut current = inductive_decl.ty;",
        "let mut current = 0;",
        "current==cursor(signature,inductive_decl.ty",
    ),
    (
        "wrong_domain_context",
        "ctx = ctx.extend(domain);",
        "ctx = ctx.extend(codomain);",
        "ctx.domains@==binders@",
    ),
    (
        "drop_parameter",
        "binders.split_off(np)",
        "binders.split_off(0)",
        "parsed(signature,level_arity",
    ),
    (
        "strict_terminal",
        "Term::Sort(Sort::Type(level))",
        "Term::Sort(Sort::Strict(level))",
        "parsed(signature,level_arity",
    ),
    ("accept_unequal_parameter", "if !same {", "if false && !same {", "assert(agrees("),
    ("retain_parameter", "&|_| false,", "&|_| true,", "assert(agrees("),
    (
        "wrong_shared_context",
        "ctx = ctx.extend(expected_param);",
        "ctx = ctx.extend(actual_param);",
        "assert(ctx.domains@",
    ),
    (
        "discard_indices",
        "all_index_types.push(index_types_m);",
        "all_index_types.push(Vec::new());",
        "assert(parsed(initial",
    ),
    (
        "discard_level",
        "inductive_levels.push(level_m);",
        "inductive_levels.push(0);",
        "assert(parsed(initial",
    ),
    (
        "zero_counts",
        ".map(Vec::len).collect()",
        ".map(|_| 0).collect()",
        "index_counts@[k]==all_index_types@[k].len()",
    ),
    (
        "wrong_ordinal",
        "mutual_index: m as u32,",
        "mutual_index: 0,",
        "assert(inductive_decl.kind",
    ),
    (
        "repeated_declaration",
        "signature.push(declarations[position + m].clone());",
        "signature.push(declarations[position].clone());",
        "assert(signature.rows@",
    ),
)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=ROOT / ".out/index-family")
    opts = parser.parse_args()
    check(opts.verus.resolve(), ROOT / ".omega", opts.out)
