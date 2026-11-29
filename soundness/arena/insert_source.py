"""Account for every statement between TermArena::insert's entry and returned handle."""

from dataclasses import dataclass
import re

from soundness.ground.driver import matching


BOUND = """let required = match &term {
    Term::Variable(index) => index.checked_add(1),
    _ => term.subterms().iter().try_fold(0u32, |required, (child, binders)| {
        Some(required.max(self.required_bindings(child)?.saturating_sub(binders)))
    }),
};"""
FLAGS = """let has_level_params = match &term {
    Term::Sort(sort) => Some(sort.level().parameter_arity() > 0),
    Term::Constant { levels, .. } => {
        Some(levels.iter().any(|level| level.parameter_arity() > 0))
    }
    _ => term.subterms().iter().try_fold(false, |has, (child, _)| {
        Some(has || self.has_level_params(child)?)
    }),
};"""
STORE = """let handle = self.terms.insert(term);
    let slot = handle.arena_index() as usize;
    if slot >= self.binding_requirements.len() {
        self.binding_requirements.resize(slot + 1, None);
    }
    self.binding_requirements[slot] = match (required, has_level_params) {
        (Some(required), Some(has_level_params)) => {
            Some((handle.generation(), required, has_level_params))
        }
        _ => None,
    };
    handle"""


def checked(actual, expected, stage):
    pattern = r"\w+|[^\w\s]"
    if re.findall(pattern, actual) != re.findall(pattern, expected):
        raise ValueError(f"Unreviewed TermArena::insert {stage}")


def fold(source, expected, function):
    head = re.match(r"\s*(let\s+\w+\s*=\s*)match\s+(&\s*\w+)\s*(?=\{)", source)
    if head is None:
        raise ValueError(f"Unreviewed TermArena::insert {function}")
    end = matching(source, head.end())
    semi = re.match(r"\s*;", source[end:])
    if semi is None:
        raise ValueError(f"Unreviewed TermArena::insert {function}")
    end += semi.end()
    original = source[:end].strip()
    checked(original, expected, function)
    return original, f"{head[1]}self.{function}({head[2]});", source[end:]


@dataclass(frozen=True)
class Insertion:
    bound: str
    flags: str
    store: str
    calls: str


def parse(source):
    sig = r"\bpub\s+fn\s+insert\(\s*&mut\s+self\s*,\s*term\s*:\s*Term\s*\)\s*->\s*TermHandle\s*"
    openings = list(re.finditer(sig + r"(?=\{)", source))
    if len(openings) != 1:
        raise ValueError("Expected one TermArena::insert definition")
    start = openings[0].end()
    body = source[start + 1:matching(source, start) - 1]
    bound, first, tail = fold(body, BOUND, "row_bound")
    flags, second, tail = fold(tail, FLAGS, "row_parameters")
    store = tail.strip()
    checked(store, STORE, "store")
    compact = re.sub(r"\s+", "", store)
    row = re.search(r"self\.terms\.insert\((\w+)\)", compact)[1]
    inputs = re.search(r"=match\((\w+),(\w+)\)", compact)
    call = f"self.insert_with_summaries({row},{inputs[1]},{inputs[2]})"
    return Insertion(bound, flags, store, "\n        ".join((first, second, call)))
