"""Connect ordinary leaf inference to the checked physical allocator and remappers."""

from pathlib import Path

from soundness.application.check import change, one
from soundness.ground.declarations import KERNEL
from soundness.ground.product_frames import exact
from soundness.receiver.example import run_example
from soundness.typing import polymorphic
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def template(name):
    return (HERE / (name + ".rs.in")).read_text(encoding="utf8")


def operands(typing, term):
    distance = one(typing, r"let distance = index\.checked_add\((\d+)\)\?;")
    shift = one(typing, r"Some\(shift\(arena, stored, 0, (distance|0)\)\)")
    successor = one(
        term,
        r"Level::Constant\(value\) => value\.checked_add\((\d+)\)\.map\(Level::Constant\)",
    )
    start = typing.index("fn infer_leaf_type(")
    leaf = typing[start : typing.index("pub(crate) fn convert_retaining(", start)]
    ordinal = one(leaf, r"let Some\(declaration\) = signature\.get\((index|0)\)")
    return distance, shift, successor, "*declaration" if ordinal == "index" else "0"


def leaf_code(values, caller="arity"):
    code = template("physical_leaf")
    for field, value in zip(
        ("DISTANCE", "SHIFT", "SUCCESSOR", "ORDINAL"), values, strict=True
    ):
        code = change(code, "@@" + field + "@@", value)
    return change(code, "@@CALLER@@", caller)


def unfold_body(conversion):
    operand = one(
        conversion,
        r"current = instantiate_levels\(arena, (body|declaration\.ty), &levels\)\.map_err",
    )
    exact(conversion, "if let Some(body) = declaration.body { budget.consume()?;")
    return change(template("unfold_body"), "@@OPERAND@@", "body" if operand == "body" else "row.ty")


def attach(program, compiler):
    typing, term, remap = [
        (compiler / KERNEL / f).read_text(encoding="utf8")
        for f in ("typing.rs", "term.rs", "substitution.rs")
    ]
    for fragment in (
        "let (position, distance) = binding_position(self.bindings.len(), index)?; let stored = self.bindings[position];",
        "let position = depth.checked_sub(usize::try_from(distance).ok()?)?; Some((position, distance))",
        "let level = sort.level().successor().ok_or(CoreError::LevelOverflow)?; Ok(arena.insert(Term::Sort(Sort::Type(level))))",
        "if levels.len() != declaration.level_arity as usize",
        "instantiate_levels(arena, declaration.ty, &levels).map_err",
    ):
        exact(typing, fragment)
    for fragment in (
        "remap(arena, term, 0, Remapping::Levels { arguments })",
        "Self::Levels { .. } => arena.has_level_params(term) == Some(false)",
        "Self::Levels { .. } | Self::Constants { .. } => 0",
        "if old_level.parameter_arity() == 0 {return Ok(term);}let level = instantiate_level(&old_level, arguments)?;",
        "if levels.iter().all(|level| level.parameter_arity() == 0) {return Ok(term);}",
        "let levels = levels.iter().map(|level| instantiate_level(level, arguments)).collect::<Result<Vec<_>, _>>()?;",
        "if let Some(&result) = mapped.get(&(term, scope)) {values.push(result);continue;}",
        "pending.extend(slots.iter().rev().map(|(term, binders)| Work::Enter {term, scope: operation.child_scope(scope, binders),}));",
        'for index in (0..slots.len()).rev() {children[index] = values.pop().expect("one result per child slot");}',
        "let changed = slots.iter().zip(children).any(|((child, _), new)| child != new);",
        "let result = if changed {let rebuilt = node.with_children(&children[..slots.len()]);arena.insert(rebuilt)} else {term};",
        'let result = values.pop().expect("the root has one remapped result");',
    ):
        exact(remap, fragment)
    exact(
        term,
        "arguments.get(usize::try_from(index).unwrap_or(usize::MAX)).cloned().ok_or(index)",
    )
    program = change(
        program,
        "impl Clone for Level {",
        template("empty_levels") + "\nimpl Clone for Level {",
    )
    return (
        polymorphic.attach(program, compiler)
        + "\nmod physical_leaves {use super::*;verus! {\n"
        + template("monomorphic_walk")
        + "\n" + unfold_body((compiler / KERNEL / "conversion.rs").read_text(encoding="utf8"))
        + "\n"
        + leaf_code(operands(typing, term), polymorphic.caller_operand(typing))
        + "\n}}\n"
    )


def check(verus, compiler, program, out):
    typing, term = [
        (compiler / KERNEL / f).read_text(encoding="utf8")
        for f in ("typing.rs", "term.rs")
    ]
    good = leaf_code(operands(typing, term))
    for name, t, u in (
        (
            "lookup_zero_shift",
            change(
                typing,
                "Some(shift(arena, stored, 0, distance))",
                "Some(shift(arena, stored, 0, 0))",
            ),
            term,
        ),
        (
            "literal_same_universe",
            typing,
            change(
                term,
                "value.checked_add(1).map(Level::Constant)",
                "value.checked_add(0).map(Level::Constant)",
            ),
        ),
        (
            "infer_first_global",
            change(
                typing,
                "let Some(declaration) = signature.get(index) else",
                "let Some(declaration) = signature.get(0) else",
            ),
            term,
        ),
    ):
        verify_case(
            verus,
            out,
            name,
            change(program, good, leaf_code(operands(t, u))),
            "synthesis(",
            module="physical_leaves",
            function="infer",
        )

    conversion = (compiler / KERNEL / "conversion.rs").read_text(encoding="utf8")
    wrong = change(conversion, "instantiate_levels(arena, body, &levels)", "instantiate_levels(arena, declaration.ty, &levels)")
    verify_case(verus, out, "unfold_declaration_type", change(program, unfold_body(conversion), unfold_body(wrong)),
                "postcondition not satisfied", module="physical_leaves", function="unfold_ordinary_body")

    wrong_slot = change(program, "let stored=bindings[pos];", "let stored=bindings[0];")
    verify_case(verus, out, "always_oldest_binding", wrong_slot, "postcondition not satisfied",
                module="physical_leaves", function="infer")

    run_example(compiler, out, "ordinary_leaf_types")
    polymorphic.controls(verus, compiler, program, out / "universe-arguments")
    run_example(compiler, out, "polymorphic_constant_type")
