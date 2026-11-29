"""Project the in-place certificate traversal up to its first arena mutation."""

import re
from pathlib import Path

from soundness.levels.check_rust import replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
TRAVERSAL = """let mut visited = Vec::new();
let mut postorder = Vec::new();
while let Some((handle, leaving)) = pending.pop() {
    let node = arena.try_node(handle).ok_or(CoreError::DummyTerm)?;
    let slot = handle.arena_index() as usize;
    if leaving {
        visited[slot] = @DONE@;
        postorder.push(handle);
        continue;
    }
    if slot >= visited.len() { visited.resize(slot + 1, 0); }
    match visited[slot] {
        @SKIP@ => continue,
        @CYCLE@ => return Err(CoreError::DummyTerm),
        _ => (),
    }
    visited[slot] = @ACTIVE@;
    pending.push((handle, @LEAVE@));
    pending.extend(node.subterms().iter().map(|(child, _)| (child, @CHILD@)));
}"""


def postorder_code(raw):
    pieces = raw.split("pub(super) fn share_certificate_in_place(")
    if len(pieces) != 2:
        raise ValueError("Expected one in-place certificate function")
    first = "let mut visited ="
    _, prefix = pieces[1].split(first, 1)
    prefix, _ = prefix.split("let mut canonical =", 1)

    def compact(text):
        return re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", text))

    grammar = re.escape(compact(TRAVERSAL))
    for label in ("DONE", "SKIP", "CYCLE", "ACTIVE"):
        grammar = grammar.replace("@" + label + "@", rf"(?P<{label}>[0-9]+)")
    for label in ("LEAVE", "CHILD"):
        grammar = grammar.replace("@" + label + "@", rf"(?P<{label}>true|false)")
    match = re.fullmatch(grammar, compact(first + prefix))
    if match is None:
        raise ValueError("Review the certificate generation lookup and traversal")
    template = (HERE / "postorder.rs.in").read_text(encoding="utf8")
    for label, value in match.groupdict().items():
        template = replace_once(template, "@@" + label + "@@", value)
    return template


CONTROLS = (
    (
        "publish_active",
        "visited[slot] = 2;",
        "visited[slot] = 1;",
        "visited@[(#[trigger] postorder@[k]).0 as int]==2",
    ),
    ("skip_unseen", "2 => continue,", "0 => continue,", "has_slot(v,slot as int)"),
    (
        "ignore_cycle",
        "1 => return Err(CoreError::DummyTerm)",
        "3 => return Err(CoreError::DummyTerm)",
        "pending@[i].0.0!=pending@[j].0.0",
    ),
    (
        "leave_unmarked",
        "visited[slot] = 1;",
        "visited[slot] = 0;",
        "visited@[pending@[j].0.0 as int]==1",
    ),
    (
        "repeat_entry",
        "pending.push((handle, true))",
        "pending.push((handle, false))",
        "pending@[p.len()-1]==(handle,true)",
    ),
    (
        "premature_child",
        "(child, false)",
        "(child, true)",
        "pending@[first.len()+j]==(node.children@[j],false)",
    ),
)
GUARDS = (
    (
        "unchecked_generation",
        "arena.try_node(handle)",
        "arena.try_node_by_slot(handle)",
    ),
    (
        "omit_edge",
        "pending.extend(node.subterms().iter()",
        "pending.extend(node.subterms().iter().skip(1)",
    ),
)


def check_postorder(verus, out, raw, build):
    """Compose each extracted fragment with the caller's shared arena definitions."""
    verify_case(verus, out, "postorder", build(postorder_code(raw)))
    start = raw.index("pub(super) fn share_certificate_in_place(")
    end = raw.index("let mut canonical =", start)
    section = raw[start:end]

    def mutate(old, new):
        return raw[:start] + replace_once(section, old, new) + raw[end:]

    for label, old, new, reason in CONTROLS:
        verify_case(verus, out, label, build(postorder_code(mutate(old, new))), reason)
    for label, old, new in GUARDS:
        try:
            postorder_code(mutate(old, new))
        except ValueError as error:
            if "Review the certificate generation" not in str(error):
                raise
            (out / (label + ".log")).write_text(str(error), encoding="utf8")
        else:
            raise ValueError("Traversal guard missed " + label)
