"""Identify physical tree witnesses with the six ordinary row-reading rules."""

from pathlib import Path

from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def fragment():
    source = (HERE / "ordinary_row.rs").read_text(encoding="utf8")
    signature = "fn ordinary_row(term: &Term) -> Option<PhysicalRow> {"
    body = source.split(signature)[1].strip().removesuffix("}").strip()
    template = (HERE / "ordinary_readback.rs.in").read_text(encoding="utf8")
    row = source.replace(
        signature,
        "fn ordinary_row(term: &Term) -> (result:Option<PhysicalRow>)\n    ensures result==project(term),\n{",
    )
    return template.replace("@@ROW@@", row).replace(
        "@@MATCH@@", body.replace("levels.is_empty()", "levels.len()==0")
    )


def check_physical_readback(verus, out, arena_model):
    source = arena_model + "\n" + fragment()
    verify_case(verus, out, "ordinary_physical_readback", source)
    for name, old, new in (
        (
            "exchange_function_and_argument",
            "PhysicalRow::Apply(*function, *argument)",
            "PhysicalRow::Apply(*argument, *function)",
        ),
        (
            "erase_universe_kind",
            "Sort::Type(Level::Constant(n))) => Some(PhysicalRow",
            "Sort::Strict(Level::Constant(n))) => Some(PhysicalRow",
        ),
        ("accept_instantiated_global", "levels.len()==0", "levels.len()<=1"),
    ):
        projection = fragment()
        if old not in projection:
            raise ValueError(f"Missing ordinary projection mutation {name}")
        changed = arena_model + "\n" + projection.replace(old, new)
        verify_case(
            verus, out, name, changed, "assertion failed", function="raw_tree_exact"
        )
