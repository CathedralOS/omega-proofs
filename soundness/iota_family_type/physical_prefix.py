"""Read the physical data writes of the native signature prefix on successful runs."""

from hashlib import sha256
from pathlib import Path

from soundness.application.check import change, one
from soundness.ground.declarations import KERNEL
from soundness.ground.product_frames import exact
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
DIGEST = "44718d8257abac1c1a5776d4d748b15d238fcb3f3a3a99b2fa51e070c23edbbd"


def project(compiler, mutation=None):
    kernel = compiler / KERNEL
    exact(
        (kernel / "signature.rs").read_text(encoding="utf8"),
        """
        let consumed = check_inductive_block(arena, &mut signature, declarations, position,
            num_mutual, num_params, num_constructors, budget, )?;
        position += consumed;
    """,
    )
    term = (kernel / "term.rs").read_text(encoding="utf8")
    exact(term, "pub enum Term { #[default] Dummy,")
    exact(
        term, "pub fn get(&self, handle:TermHandle)->Term { self.node(handle).clone() }"
    )
    exact(
        term,
        "pub(crate) fn node(&self, handle:TermHandle)->&Term {self.terms.get(handle)}",
    )
    arena = compiler / "source-rust/foundation/arena/src/arena.rs"
    exact(
        arena.read_text(encoding="utf8"),
        """
        match self.try_get(handle) { Some(item) => item, None if !handle.is_valid() => &self.dummy,
            None => refuse_unresolved("get", handle.arena_index(), handle.generation()), }
    """,
    )
    rust = (compiler / KERNEL / "inductive.rs").read_text(encoding="utf8")
    source = rust[
        rust.index("fn unwind_app(") : rust.index(
            "    // 4. Compute canonical recursor types"
        )
    ]
    if sha256(source.encode()).hexdigest() != DIGEST:
        raise ValueError(
            "Review the native prefix's head checks, field positions and row traversal"
        )
    if mutation:
        source = change(source, *mutation)
    parts = [
        (HERE / f"prefix_{name}.rs.in").read_text(encoding="utf8")
        for name in ("heads", "ctors", "walk")
    ]
    code = "\n".join(parts)
    # The three occurrence decisions classify whole fields, then separately
    # exclude mutual ordinals in recursive input domains and family indices.
    for operand, projected in (
        ("domain", "domain"),
        ("arg_dom", "arg_dom"),
        ("idx", "index_terms[j]"),
    ):
        condition = one(
            source,
            rf"if (false && |)contains_any_inductive\(arena, {operand}, base, num_mutual\) \{{",
        )
        guard = (
            f"if block_occurrence::contains_any_inductive(arena,{projected},base,nm)"
        )
        code = change(code, guard, guard.replace("if ", "if " + condition, 1))
    field_index = one(source, r"let field_index = field_types\.len\(\)([^;]*);")
    field_index = {
        "": "fields.len()",
        ".wrapping_add(1)": "fields.len().wrapping_add(1)",
    }[field_index]
    code = change(
        code, "let field_index=fields.len();", f"let field_index={field_index};"
    )
    declared = one(
        source, r"let matched_m = \((declaration - base|declaration)\) as usize;"
    )
    code = change(
        code,
        "let matched=(declaration-base) as usize;",
        f"let matched=({declared}) as usize;",
    )
    family = one(source, r"all_index_types.push\((index_types_m|params_m)\);")
    if family != "index_types_m":
        raise ValueError(
            "Review which family telescope reaches the constructor and recursor loops"
        )
    expected = one(
        source,
        r"num_mutual,\s*(Some\(target_m\)|None),\s*&index_counts,\s*level_arity,\s*np,\s*field_types.len\(\),",
    )
    if expected == "None":
        code = change(
            code, "fields.len(),indices,Some(target)", "fields.len(),indices,None"
        )
    target = one(
        source, r"target_inductive: (target_m|num_mutual as usize),\s*field_types,"
    )
    value = "target" if target == "target_m" else "nm as usize"
    return change(
        code,
        "ParsedConstructor{target_inductive:target,",
        f"ParsedConstructor{{target_inductive:{value},",
    )


def controls(verus, compiler, program, out):
    good = project(compiler)
    for name, before, after, function, message in (
        (
            "skip_recursive_metadata",
            "if contains_any_inductive(arena, domain, base, num_mutual) {",
            "if false && contains_any_inductive(arena, domain, base, num_mutual) {",
            "parse_constructor",
            "precondition not satisfied",
        ),
        (
            "retain_a_recursive_input_domain",
            "if contains_any_inductive(arena, arg_dom, base, num_mutual) {",
            "if false && contains_any_inductive(arena, arg_dom, base, num_mutual) {",
            "recursive_field",
            "invariant not satisfied",
        ),
        (
            "retain_a_recursive_index",
            "if contains_any_inductive(arena, idx, base, num_mutual) {",
            "if false && contains_any_inductive(arena, idx, base, num_mutual) {",
            "inductive_head",
            "assertion failed",
        ),
        (
            "unbounded_family_ordinal",
            "let matched_m = (declaration - base) as usize;",
            "let matched_m = (declaration) as usize;",
            "inductive_head",
            "index in bounds for this access",
        ),
        (
            "record_next_field",
            "let field_index = field_types.len();",
            "let field_index = field_types.len().wrapping_add(1);",
            "parse_constructor",
            "precondition not satisfied",
        ),
        (
            "allow_sibling_constructor_result",
            "Some(target_m),",
            "None,",
            "parse_constructor",
            "returned@==p.target_inductive",
        ),
        (
            "publish_past_family_count",
            "target_inductive: target_m,",
            "target_inductive: num_mutual as usize,",
            "parse_constructor",
            "postcondition not satisfied",
        ),
    ):
        verify_case(
            verus,
            out,
            name,
            change(program, good, project(compiler, (before, after))),
            message,
            module="native_builder",
            function=function,
        )
