"""Verify the application's replace_head_focus path against the generational term store."""

import hashlib
from pathlib import Path

from soundness.levels.check_rust import replace_once, unique_match
from soundness.reduction.check_focus import KERNEL, term_layout
from soundness.reduction.check_rebuild import rebuild_body
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def fragment(compiler):
    conversion = (compiler / KERNEL / "conversion.rs").read_text(encoding="utf8")
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    arena = (compiler / "source-rust/foundation/arena/src/arena.rs").read_text(
        encoding="utf8"
    )
    body = unique_match(
        conversion,
        r"fn replace_head_focus\(\s*arena: &mut TermArena,\s*parent: TermHandle,\s*slot: usize,\s*head: TermHandle,\s*\) -> TermHandle \{(.*?)^\}",
    )
    focus = unique_match(
        conversion,
        r"fn weak_head_focus\(node: &Term\) -> Option<\(TermHandle, usize\)> (\{.*?^\})",
    )
    eq = unique_match(
        arena,
        r"impl<T> PartialEq for Handle<T> \{\s*#\[inline\]\s*fn eq\(&self, other: &Self\) -> bool \{(.*?)^    \}",
    )
    # On a live key, node takes get's successful try_get arm.
    unique_match(
        term,
        r"fn node\(&self, handle: TermHandle\) -> &Term \{\s*(self\.terms\.get\(handle\))\s*\}",
    )
    unique_match(
        arena,
        r"pub fn get\(&self, handle: Handle<T>\) -> &T \{\s*match self\.try_get\(handle\) \{\s*(Some\(item\) => item),",
    )
    _, layout = term_layout(compiler)
    expanded = rebuild_body(compiler, layout)
    arm = unique_match(
        expanded, r"(Term::Apply\s*\{\s*\.\.\s*\}\s*=>\s*Term::Apply\s*\{[^}]*\},)"
    )
    # ordered_edges in the arena model already proves the expanded subterms arm.
    # Its Vec represents the occupied prefix traversed by this concrete iterator.
    adapter = unique_match(
        term,
        r"^(pub\(crate\) const MAX_SUBTERMS: usize = \d+;.*?^impl Subterms \{.*?^\})",
    )
    if (
        hashlib.sha256(adapter.encode()).hexdigest()
        != "406bf1e22cadfdd2a0cdd5784a75d6a7eb51bec0e8bd0b0e12ffaa7aaa56f780"
    ):
        raise ValueError("Review the ordered subterm iterator")
    body = replace_once(body, "arena.node(parent)", "arena.try_node(parent).unwrap()")
    body = replace_once(body, "node.subterms()", "node.ordered_edges()")
    body = replace_once(body, "super::term::MAX_SUBTERMS", "4")
    # Spell out enumerate over the initialized prefix for Verus. Keep the physical
    # assignment from the original loop so its destination and its value are checked.
    loop, copy = unique_match(
        body,
        r"(for \(index, \(child, _\)\) in slots\.iter\(\)\.enumerate\(\) \{\s*([^{};]+;)\s*\})",
    )
    body = replace_once(
        body,
        loop,
        """
    proof { reveal(edges); }
    let mut index: usize = 0;
    while index < slots.len()
        invariant slots.len() == 2, index <= slots.len(),
            slots@[0].0 == function, slots@[1].0 == argument,
            forall|i:int| 0 <= i < index ==> #[trigger] children@[i] == slots@[i].0,
        decreases slots.len() - index,
    {
        let (child, _) = slots[index];
        """
        + copy
        + """
        index += 1;
    }""",
    )
    body = replace_once(
        body, "children[slot] == head", "children[slot].same_focus(&head)"
    )
    body = replace_once(
        body,
        "node.with_children(&children[..slots.len()])",
        "rebuild_apply(node, &children.as_slice()[..slots.len()])",
    )
    body = replace_once(
        body, "arena.insert(node)", "arena.insert_with_summaries(node, required, flag)"
    )
    src = (HERE / "head_rebuild.rs.in").read_text(encoding="utf8")
    for name, code in (
        ("EQUALITY", eq),
        ("FOCUS", focus),
        ("APPLY_ARM", arm),
        ("BODY", body),
    ):
        src = replace_once(src, "@@" + name + "@@", code)
    return src


def check(verus, compiler, out, model):
    tail = fragment(compiler)
    verify_case(verus, out, "head_rebuild", model + tail)
    for label, old, new, owner in (
        (
            "ignore_focus_generation",
            " && self.generation == other.generation",
            "",
            "Handle::same_focus",
        ),
        (
            "overwrite_saved_argument",
            "children[slot] = head",
            "children[1] = head",
            "replace_application_focus",
        ),
        (
            "return_unrebuilt_parent",
            "arena.insert_with_summaries(node, required, flag)",
            "parent",
            "replace_application_focus",
        ),
    ):
        changed = replace_once(tail, old, new)
        verify_case(
            verus,
            out,
            label,
            model + changed,
            "postcondition not satisfied",
            function=owner,
        )
