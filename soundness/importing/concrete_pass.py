"""Check the production child order, sharing table and arena across the whole pass."""

import re
from pathlib import Path

from soundness.importing.arena_order import arena_order_fragment
from soundness.importing.canonical import canonical_code
from soundness.importing.concrete_driver import driver
from soundness.importing.concrete_receiver import receiver
from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def concrete_pass(source):
    canonical = canonical_code(source)
    child = unique_match(
        canonical, r"children\[index\]=canonical\[(child|handle)\.0 as usize\];"
    )
    if "if changed {insert(&key)?} else {handle}" not in canonical:
        raise ValueError("Review the concrete syntax table's unchanged row selection")
    body = (HERE / "concrete_pass.rs.in").read_text(encoding="utf-8")
    return replace_once(
        body, "@@CHILD@@", {"child": "child", "handle": "original"}[child]
    )


def concrete_program(compiler, sources, stored):
    raw = sources["certificate.rs"]
    signature = sources["signature.rs"]
    passes = "\n".join((stored, arena_order_fragment(raw), concrete_pass(raw)))
    cert = concrete_certificate(raw, signature)
    return "\n".join((passes, cert, driver(compiler), receiver(compiler)))


def check_pass(verus, compiler, sources, stored, out):
    from soundness.ground.driver import check as check_atomic_driver

    raw = sources["certificate.rs"]
    signature = sources["signature.rs"]
    cert = concrete_certificate(raw, signature)
    module = concrete_program(compiler, sources, stored)
    verify_case(verus, out, "concrete_receiver", module)
    check_atomic_driver(verus, compiler, out / "atomic", module)

    # Change the Rust operands before projecting them into the concrete pass.
    for name, old, new, before, after, reason in (
        (
            "use_parent_slot",
            "children[index] = canonical[child.arena_index() as usize];",
            "children[index] = canonical[handle.arena_index() as usize];",
            concrete_pass(raw),
            concrete_pass,
            "assertion failed",
        ),
        (
            "remap_witness_to_theorem",
            "certificate.term = shared(certificate.term);",
            "certificate.term = shared(certificate.expected);",
            cert,
            lambda changed: concrete_certificate(changed, signature),
            "postcondition not satisfied",
        ),
    ):
        mutant = replace_once(raw, old, new)
        verify_case(
            verus, out, name, replace_once(module, before, after(mutant)), reason
        )

    for name, old, new, reason in (
        (
            "skip_canonical_byte_comparison",
            "diff_key(&encode_mathematical_certificate(&value.arena,&value.certificate)?,bytes.as_slice())",
            "diff_key(bytes,bytes.as_slice())",
            "postcondition not satisfied",
        ),
        (
            "publish_child_as_parent",
            "canonical[original.arena_index() as usize]=h;",
            "canonical[original.arena_index() as usize]=kids[0];",
            "assertion failed",
        ),
        (
            "lose_input_trees",
            "ensures final(arena).terms.keeps(&old(arena).terms),r matches Ok(s)",
            "ensures r matches Ok(s)",
            "precondition not satisfied",
        ),
        (
            "check_witness_against_itself",
            "Operation::Check { term, expected },",
            "Operation::Check { term, expected: term },",
            "postcondition not satisfied",
        ),
        (
            "skip_reported_dependencies",
            "let closure = certificate_assumption_closure(&decoded.arena, &decoded.certificate);",
            "let closure = BTreeSet::<u32>::new();",
            "postcondition not satisfied",
        ),
    ):
        verify_case(verus, out, name, replace_once(module, old, new), reason)


def concrete_certificate(source, signature):
    from soundness.importing.check import certificate_code, share_code

    decls = certificate_code(source, signature, "")
    decls = decls[: decls.index("#[verifier::loop_isolation(false)]")]
    # Instantiate the shared certificate view with actual finite syntax.
    # Slot and generation pairs identify source handles in certificate fields.
    decls = replace_once(decls, "type TermHandle=H;", "")
    decls = decls.replace(": TermHandle", ": H").replace(
        "Option<TermHandle>", "Option<H>"
    )
    decls = re.sub(r"\bint\b", "Option<Tree>", decls) + "}\n"
    share = share_code(source)
    roots = share[: share.index("fn shared(")]
    roots = replace_once(
        roots,
        "ensures final(roots)@.contains(h),",
        "ensures final(roots)@.to_set()==old(roots)@.to_set().insert(h),final(roots)@.contains(h),",
    )
    roots = replace_once(
        roots,
        "    roots.push(h);",
        "    roots.push(h);\n    broadcast use {vstd::seq::group_seq_axioms,vstd::seq_lib::group_seq_properties};\n    assert(roots@.to_set() =~= before.to_set().insert(h));",
    )
    roots = replace_once(
        roots,
        "fn roots(c:&Certificate)->(roots:Vec<H>) ensures has_roots(c,roots@)",
        "fn roots(c:&Certificate,allowed:Ghost<Set<H>>)->(roots:Vec<H>) requires fields_in(c,allowed@), ensures has_roots(c,roots@),roots@.to_set().subset_of(allowed@)",
    )
    roots = roots.replace(
        "        invariant", "        invariant roots@.to_set().subset_of(allowed@),"
    )
    remap = share[share.index("    let mut signature=Vec::new();") :]
    remap = replace_once(
        remap,
        "dest(#[trigger] context@[j])==foreign(initial,c.context@[j])",
        "tree_at(&a.terms,#[trigger] context@[j])==tree_at(&start.terms,c.context@[j])",
    )
    template = (HERE / "concrete_certificate.rs.in").read_text(encoding="utf-8")
    return decls + roots + "}\n" + replace_once(template, "@@REMAP@@", remap)
