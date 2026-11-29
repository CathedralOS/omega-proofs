"""Verify the validation and metadata publication tail of check_inductive_block."""

import argparse
import json
import re
import subprocess
from pathlib import Path

import verify
from soundness.conversion.check import ROOT, one, replace, require
from soundness.inductive.check import BLOB, RUST
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
SIGNATURE = RUST.replace("inductive.rs", "signature.rs")


def sources(compiler):
    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    if git("rev-parse", "HEAD") != (ROOT / "omega-revision").read_text().strip():
        raise ValueError("wrong Omega revision")
    for name, blob in [
        (RUST, BLOB),
        (SIGNATURE, "3e79e7eb1e5c432b467c3dc456dc9bc4522cc1a1"),
    ]:
        if (
            git("hash-object", "--path", name, name) != blob
            or git("rev-parse", "HEAD:" + name) != blob
        ):
            raise ValueError(f"review changed source {name}")
    src = (compiler / RUST).read_text()
    sig = (compiler / SIGNATURE).read_text()
    for call in [
        "Rc::make_mut(&mut self.constructors).insert(index, info);",
        "Rc::make_mut(&mut self.recursors).insert(index, info);",
        "Rc::make_mut(&mut self.declarations).push(declaration);",
        "let consumed = check_inductive_block(arena,&mut signature,declarations,position,num_mutual,num_params,num_constructors,budget,)?; position += consumed;",
    ]:
        require(sig, call)
    for item in [
        "let block_len = 2 * nm + nc;",
        "let level_arity = declarations[position].level_arity;",
        "all_index_types.push(index_types_m);",
        "let index_counts: Vec<usize> = all_index_types.iter().map(Vec::len).collect();",
        "for m in 0..nm { signature.push(declarations[position + m].clone()); }",
        "let ctor_pos = position + nm + c; let ctor_decl = &declarations[ctor_pos];",
        "let target_m = (inductive - base) as usize;",
        "if constructor_index != c as u32 || inductive < base || inductive >= base.saturating_add(num_mutual) || ctor_decl.body.is_some() || ctor_decl.level_arity != level_arity",
        "target_inductive: target_m,field_types,recursive_fields,output_indices,",
        "parsed_ctors.push(parsed);",
    ]:
        require(src, item)
    return src


def program(source):
    raw_header = one(
        source,
        r"for c in 0\.\.nc \{\s*(let ctor_pos = position \+ nm \+ c;.*?let target_m = \(inductive - base\) as usize;)",
    )
    raw_header = (
        raw_header.replace("DeclarationKind::", "Kind::")
        .replace("SignatureCheckError {", "Error {")
        .replace("CoreError::", "Reason::")
    )
    start = source.index("// 4. Compute canonical recursor types")
    end = source.index("\nfn build_recursor_type(", start)
    tail = source[start:end]
    extracted = one(
        tail,
        r"for m in 0\.\.nm \{(.*?)\n    \}\s*// 5\..*?let mut rules = Vec::with_capacity\(nc\);\s*for \(c, parsed\) in parsed_ctors.into_iter\(\).enumerate\(\) \{(.*?)\n    \}\s*let shared_rules = Rc::new\(rules\);\s*for \(m, &ni\) in index_counts.iter\(\).enumerate\(\) \{(.*?)\n    \}\s*Ok\(block_len\)\s*\}\s*$",
    )
    validate, ctor, rec = extracted
    validate = (
        validate.replace("DeclarationKind::", "Kind::")
        .replace("CoreError::", "Reason::")
        .replace("SignatureCheckError {", "Error {")
    )
    validate = validate.replace("arena.structurally_equal", "structurally_equal")
    # Formation supplied the three borrowed tables. Their order in the application is preserved.
    validate = replace(validate, "            arena,\n", "")
    validate = (
        validate.replace("&param_types,", "param_types,")
        .replace("&all_index_types,", "all_index_types,")
        .replace("&parsed_ctors,", "parsed_ctors,")
    )

    def push(s):
        return re.sub(
            r"signature.push\((declarations\[[^\]]+\]).clone\(\)\);",
            r"signature.declarations.push(\1);",
            s,
        )

    ctor_open, ctor_args, rules = one(
        push(ctor),
        r"^(.*?)signature.register_constructor\(\s*ctor_idx,\s*ConstructorInfo \{(.*?)\},\s*\);\s*(rules.push\(RecursorRule \{.*?\}\);)\s*$",
    )
    rec_open, rec_args = one(
        push(rec),
        r"^(.*?)signature.register_recursor\(\s*rec_idx,\s*RecursorInfo \{(.*?)\},\s*\);\s*$",
    )
    # Parsed fields are immutable in this suffix. Sharing a row models moving it into its rule.
    rules = rules.replace("RecursorRule {", "Rule {").replace(
        "recursive_fields: parsed.recursive_fields,",
        "recursive_fields: Rc::clone(&parsed.recursive_fields),",
    )
    rules = rules.replace(
        "recursive_fields: Vec::new(),", "recursive_fields: Rc::new(Vec::new()),"
    )
    frame = (HERE / "Registration.rs.in").read_text().replace("@@HEADER@@", raw_header)
    for key, value in [
        ("VALIDATE", validate),
        ("CTOR", ctor_open + "let info=Ctor{" + ctor_args + "};"),
        ("RULE", rules),
        ("REC", rec_open + "let info=Rec{" + rec_args + "};"),
    ]:
        frame = replace(frame, "@@" + key + "@@", value)
    return frame


def check(verus, compiler, out):
    source = sources(compiler)
    verify_case(verus, out, "registration", program(source))
    prefix, marker, tail = source.partition("// 4. Compute canonical recursor types")
    tail, end, remainder = tail.partition("\nfn build_recursor_type(")
    variants = [
        (
            name,
            "register",
            prefix + marker + replace(tail, before, after) + end + remainder,
        )
        for name, before, after in CONTROLS
    ]
    variants.append(
        (
            "outside_constructor_family",
            "constructor_owner",
            replace(
                source,
                "inductive >= base.saturating_add(num_mutual)",
                "inductive > base.saturating_add(num_mutual)",
            ),
        )
    )
    for name, function, changed in variants:
        model = program(changed)
        path = out / (name + ".rs")
        path.write_text(model, encoding="utf-8")
        result = subprocess.run(
            [
                verus,
                "--crate-type=lib",
                "--verify-root",
                "--verify-function",
                function,
                path,
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if (
            not result.returncode
            or not re.search(
                r"^verification results:: \d+ verified, 1 errors \(partial verification",
                report,
                re.MULTILINE,
            )
            or "rlimit) exceeded" in report
            or not any(
                x in report
                for x in [
                    "assertion failed",
                    "precondition not satisfied",
                    "postcondition not satisfied",
                    "invariant not satisfied",
                ]
            )
        ):
            raise RuntimeError(f"expected a proof failure for {name}:\n{report}")
    compiled(compiler, out)


CONTROLS = [
    (
        "wrong_type_owner",
        "inductive: base + m as u32,\n            })",
        "inductive: base,\n            })",
    ),
    ("permit_recursor_body", "rec_decl.body.is_some()", "false"),
    (
        "check_wrong_arity",
        "rec_decl.level_arity != level_arity + 1",
        "rec_decl.level_arity != level_arity",
    ),
    (
        "compare_type_to_itself",
        "rec_decl.ty, expected_rec_ty",
        "rec_decl.ty, rec_decl.ty",
    ),
    (
        "build_type_for_first_member",
        "            m,\n            level_arity,",
        "            0,\n            level_arity,",
    ),
    (
        "register_constructor_too_early",
        "let ctor_idx = base + num_mutual + c as u32;",
        "let ctor_idx = base + c as u32;",
    ),
    (
        "swap_constructor_declaration",
        "declarations[position + nm + c].clone()",
        "declarations[position + nm].clone()",
    ),
    ("lose_constructor_target", "base + parsed.target_inductive as u32", "base"),
    ("lose_constructor_ordinal", "constructor_index: c,", "constructor_index: 0,"),
    ("wrong_field_count", "num_fields: parsed.field_types.len(),", "num_fields: np,"),
    (
        "drop_recursion_specs",
        "recursive_fields: parsed.recursive_fields,",
        "recursive_fields: Vec::new(),",
    ),
    (
        "register_recursor_too_early",
        "let rec_idx = base + num_mutual + num_constructors + m as u32;",
        "let rec_idx = base + num_mutual + m as u32;",
    ),
    ("wrong_index_count", "num_indices: ni,", "num_indices: np,"),
    ("wrong_minor_count", "num_minors: nc,", "num_minors: nm,"),
    ("wrong_block_base", "block_base: base,", "block_base: 0,"),
    (
        "wrong_recursor_member",
        "inductive: base + m as u32,\n                block_base:",
        "inductive: base,\n                block_base:",
    ),
    (
        "wrong_recursor_level",
        "inductive_level_arity: level_arity,",
        "inductive_level_arity: 0,",
    ),
    ("wrong_mutual_count", "num_mutual: nm,", "num_mutual: nc,"),
]


def compiled(compiler, out):
    manifest = out.resolve() / "Cargo.toml"
    kernel = (
        compiler.resolve()
        / "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical"
    )
    manifest.write_text(
        '[package]\nname="omega-iota-registration"\nversion="0.1.0"\nedition="2024"\n'
        '[[bin]]\nname="iota-registration"\npath='
        + json.dumps((HERE / "Probe.rs").as_posix())
        + "\n[dependencies]\nmathematical-kernel={path="
        + json.dumps(kernel.as_posix())
        + "}\n",
        encoding="utf-8",
    )
    flags = [
        "--offline",
        "--manifest-path",
        manifest,
        "--target-dir",
        ROOT / "receiver/target",
    ]
    verify.run(["mbx", "clippy", *flags, "--all-targets", "--", "-D", "warnings"])
    (out / "kernel.log").write_text(
        verify.run(["mbx", "run", *flags]), encoding="utf-8"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--verus", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=ROOT / ".out/iota-registration")
    args = parser.parse_args()
    check(args.verus, ROOT / ".omega", args.out)
