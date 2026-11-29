"""Project the in-place term canonicalization loop from the pinned certificate source."""

from pathlib import Path

from soundness.inference_cache.check import checked_body
from soundness.levels.check_rust import replace_once, unique_match

HERE = Path(__file__).resolve().parent
LOOP = """let mut canonical = vec![TermHandle::invalid(); visited.len()];
    let mut syntax = HashMap::with_capacity(postorder.len());
    for handle in postorder {
        let node = arena.node(handle);
        let slots = node.subterms();
        let mut children = [handle; MAX_SUBTERMS];
        let mut changed = false;
        for (index,(child,_)) in slots.iter().enumerate() {
            children[index] = canonical[CHILD.arena_index() as usize];
            changed |= children[index] != child;
        }
        let shared = if changed {
            let term = node.with_children(&children[..slots.len()]);
            *syntax.entry(term).or_insert_with_key(|term| arena.insert(term.clone()))
        } else {
            *syntax.entry(node.clone()).or_insert(ORIGINAL)
        };
        canonical[handle.arena_index() as usize] = shared;
    }"""


def loop_body(raw):
    return unique_match(
        raw,
        r"^        (let mut canonical = vec!\[.*?^        \})\n        let shared = \|handle:",
    )


def canonical_code(raw):
    loop = loop_body(raw)
    child = unique_match(
        loop,
        r"children\[index\] = canonical\[(child|handle)\.arena_index\(\) as usize\];",
    )
    original = unique_match(
        loop, r"\.entry\(node\.clone\(\)\)\.or_insert\((handle|children\[0\])\)"
    )
    checked_body(
        loop,
        LOOP.replace("CHILD", child).replace("ORIGINAL", original),
        "in-place canonicalization",
    )
    return (
        (HERE / "canonical.rs.in")
        .read_text(encoding="utf8")
        .replace("@@CHILD_SLOT@@", child)
        .replace("@@ORIGINAL@@", original)
    )


def source_controls(raw):
    for before, after in [
        ("children[index] != child", "children[index] == child"),
        (
            "let term = node.with_children(&children[..slots.len()]);",
            "let term = node.clone();",
        ),
        (
            "canonical[handle.arena_index() as usize] = shared;",
            "canonical[handle.arena_index() as usize] = handle;",
        ),
    ]:
        body = loop_body(raw)
        changed = replace_once(raw, body, replace_once(body, before, after))
        try:
            canonical_code(changed)
        except ValueError:
            continue
        raise ValueError(f"Unexpectedly accepted changed canonicalization: {after}")


def canonical_mutants(raw):
    for name, before, after, error in [
        (
            "read_parent_slot",
            "canonical[child.arena_index() as usize]",
            "canonical[handle.arena_index() as usize]",
            "invariant not satisfied",
        ),
        (
            "intern_first_child",
            ".entry(node.clone()).or_insert(handle)",
            ".entry(node.clone()).or_insert(children[0])",
            "precondition not satisfied",
        ),
    ]:
        yield name, canonical_code(replace_once(raw, before, after)), error
