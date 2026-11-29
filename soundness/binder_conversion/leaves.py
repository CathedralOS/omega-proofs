"""Read the normalized type-leaf decisions for the nested binder proof."""

from pathlib import Path

from soundness.conversion.check import one, replace, require

HERE = Path(__file__).resolve().parent


def leaf_source(src):
    term = src["term.rs"]
    raw = one(
        src["typing.rs"],
        r"fn enter_heads<'a>\(.*?Ok\(match \(arena.get\(left\), arena.get\(right\)\) \{(.*?^            \}\))",
    )
    typing = " ".join(raw.split())
    model = (HERE / "Leaves.lean.in").read_text(encoding="utf-8")
    require(
        term,
        """pub fn sorts_equal(left: &Sort, right: &Sort) -> bool {
        match (left, right) { (Sort::Type(left), Sort::Type(right)) | (Sort::Strict(left), Sort::Strict(right)) => {
            levels_equal(left, right) } _ => false, } }""",
    )
    require(
        typing,
        "(Term::Sort(left), Term::Sort(right)) => Step::Complete(sorts_equal(&left, &right)),",
    )
    require(
        typing,
        """(Term::Two, Term::Two) | (Term::TwoZero, Term::TwoZero) |
            (Term::TwoOne, Term::TwoOne) | (Term::Empty, Term::Empty) => Step::Complete(true),""",
    )
    require(typing, '_ => unreachable!("one lambda is present"),')
    require(typing, "_ => Step::Complete(false), })")
    model = replace(model, "@@SORT@@", "decide (l = r) && test a b")
    var = one(
        typing,
        r"\(Term::Variable\(left\), Term::Variable\(right\)\) => Step::Complete\((left == (?:right|left))\)",
    )
    model = replace(model, "@@VARIABLE@@", var.replace("==", "="))
    left, right, ln, rn, it, zipped, first, second = one(
        typing,
        r"levels: rl, \}, \) => Step::Complete\( (left|right) == (left|right) && (ll|rl).len\(\) == (ll|rl).len\(\) && (ll|rl) .iter\(\) .zip\(&(ll|rl)\) .all\(\|\(left, right\)\| levels_equal\((left|right), (left|right)\)\), \)",
    )
    vec = lambda name: {"ll": "a", "rl": "b"}[name]
    pos = lambda name: {"left": "pair.1", "right": "pair.2"}[name]
    model = replace(
        model,
        "@@VEC@@",
        f"decide ({vec(ln)}.length = {vec(rn)}.length) && ({vec(it)}.zip {vec(zipped)}).all (fun pair => test {pos(first)} {pos(second)})",
    )
    return replace(
        model, "@@CONSTANT@@", f"decide ({left} = {right}) && levelVector test ls rs"
    )
