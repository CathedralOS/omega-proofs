"""Instantiate certificate traversal with the checked Rust generational arena."""

import subprocess
from pathlib import Path

from soundness.arena_tree.check import model
from soundness.importing.postorder import postorder_code
from soundness.levels.check_rust import VERUS, replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = (
    "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/certificate.rs"
)
BLOB = "c87e097be133743b92571bdf87d2ecb0296716d6"


def arena_order_code(compiler):
    revision = (ROOT / "omega-revision").read_text().strip()
    for args, expected in (
        (["rev-parse", "HEAD"], revision),
        (["rev-parse", "HEAD:" + SOURCE], BLOB),
        (["hash-object", "--path", SOURCE, SOURCE], BLOB),
    ):
        if (
            subprocess.check_output(["git", "-C", compiler, *args], text=True).strip()
            != expected
        ):
            raise ValueError("Review the in-place certificate traversal")
    raw = (compiler / SOURCE).read_text(encoding="utf8")
    return model(compiler) + "\n" + arena_order_fragment(raw)


def arena_order_fragment(raw):
    traversal = postorder_code(raw)
    # A shared borrow fixes the snapshot for the whole DFS. The only changed
    # parameter supplies concrete reads for the original arena identity.
    traversal = traversal.replace("id:u64", "id:&TermArena")
    concrete = (HERE / "arena_order.rs.in").read_text(encoding="utf8")
    return replace_once(concrete, "@@POSTORDER@@", traversal)


def check_arena_order(verus, compiler, out):
    if VERUS not in subprocess.check_output([verus, "--version"], text=True):
        raise ValueError("Expected the pinned Verus version")
    source = arena_order_code(compiler)
    verify_case(verus, out, "concrete_postorder", source)
    for name, old, new, diagnostic in (
        (
            "lookup_by_wrong_generation",
            "let row=a.try_node(unpack(h))?;",
            "let row=a.try_node(unpack((h.0,0)))?;",
            "postcondition not satisfied",
        ),
        (
            "read_first_edge",
            "children.push(pack(edges[k].0));",
            "children.push(pack(edges[0].0));",
            "invariant not satisfied",
        ),
        (
            "admit_dummy_as_syntax",
            "requires ordered(a,v,n), without_dummy(a,v), upto<=v.len(),",
            "requires ordered(a,v,n), upto<=v.len(),",
            "precondition not satisfied",
        ),
    ):
        verify_case(verus, out, name, replace_once(source, old, new), diagnostic)
