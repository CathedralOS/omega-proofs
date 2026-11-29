"""Bind each recursor builder phase to its operations on the physical term arena."""

import re
from hashlib import sha256
from pathlib import Path

from soundness.application.check import change, one
from soundness.ground.declarations import KERNEL
from soundness.ground.product_frames import exact
from soundness.iota_family_type import physical_occurrence, physical_prefix
from soundness.iota_formation import sites
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
BODY_SHA256 = "020ade5f9fe0a349a0f343e20bc332fa440db976361a8dabd42aa13f36084b4f"

# Every binary allocation in source order. The typed helpers factor applications
# of descending variables, shifted index lists, and reverse telescope wrapping.
BINARY_WRITES = """
major_ty Apply major_ty p_var
major_ty Apply major_ty i_var
ty Pi major_ty motive_sort
ty Pi shifted_idx ty
codomain Apply codomain shifted_all
ctor_app Apply ctor_app p_var
ctor_app Apply ctor_app f_var
codomain Apply codomain ctor_app
ih Apply ih s2
f_app Apply f_app x_var
ih Apply ih f_app
ih Pi s2 ih
minor Pi ih minor
minor Pi shifted_field minor
result Apply result i_var
result Apply result major_var
major_domain Apply major_domain p_var
major_domain Apply major_domain i_var
result Pi major_domain result
result Pi shifted_idx result
result Pi minor_ty result
result Pi motive_ty result
result Pi param_ty result
""".strip()


def template(name):
    return (HERE / name).read_text(encoding="utf8")


def module(compiler, mutation=None):
    source = (compiler / KERNEL / "inductive.rs").read_text(encoding="utf8")
    body = sites.builder(source)
    if sha256(body.encode()).hexdigest() != BODY_SHA256:
        raise ValueError(
            "Review the recursor type builder's allocation and binder order"
        )
    # The existing nine-site check verifies consecutive shifts consume the
    # preceding result. Its variable proof also binds each descending index.
    sites.project(source)
    exact(
        source,
        "fn identity_levels(arity:u32)->Vec<Level>{(0..arity).map(Level::Parameter).collect()}",
    )
    exact(
        source,
        "let nm=num_mutual as usize;let nc=num_constructors as usize;let block_len=2*nm+nc;"
        "if nm==0||position+block_len>declarations.len(){",
    )
    exact(
        source,
        "let base=u32::try_from(position).map_err(|_|SignatureCheckError{"
        "declaration:position,error:CoreError::InvalidInductiveDeclaration,})?;",
    )
    exact(source, "let rec_pos=position+nm+nc+m;let rec_decl=&declarations[rec_pos];")
    exact(
        source,
        "let expected_rec_ty=build_recursor_type(arena,base,m,level_arity,&param_types,&all_index_types,&parsed_ctors,);",
    )
    exact(source, "if !arena.structurally_equal(rec_decl.ty,expected_rec_ty)")
    if mutation:
        body = change(body, *mutation)

    pairs = re.findall(
        r"(?:let (?:mut )?)?(\w+) = arena.insert\(Term::(Apply|Pi) \{\s*\w+: (\w+),\s*\w+: (\w+),\s*\}\)",
        body,
    )
    if BINARY_WRITES.splitlines() != [" ".join(row) for row in pairs]:
        raise ValueError(
            "Review each recursor Pi domain, application argument and destination"
        )
    constants = re.findall(
        r"arena.insert\(Term::Constant \{\s*declaration: ([^,]+),\s*levels: id_levels(?:\.clone\(\))?,\s*\}\)",
        body,
    )
    if len(constants) != 3:
        raise ValueError(
            "Review the constants generated for motives, constructors and the selected family"
        )
    motive, ctor, tail = constants
    expressions = {
        "base + m as u32": "d.base+m as u32",
        "base + (nm + c) as u32": "d.base+(d.nm+c) as u32",
        "base + target_m as u32": "d.base+m as u32",
        "(base + target_m as u32).wrapping_add(1)": "(d.base+m as u32).wrapping_add(1)",
    }
    fields = one(
        body,
        r"for \(j, &field_ty\) in ctor\.(field_types|output_indices)\.iter\(\)\.enumerate\(\)\.rev\(\)",
    )
    indices = one(body, r"for &idx_arg in &rec\.(index_args|arg_binders) \{")
    motives = one(body, r"for &motive_ty in (motive_tys|minor_tys)\.iter\(\)\.rev\(\)")

    parts = [
        template("builder_" + section + ".rs.in")
        for section in (
            "arena",
            "sequences",
            "families",
            "minors",
            "result",
            "admission",
        )
    ]
    code = "\n".join(parts)
    for name, value in (
        ("MOTIVE_ORDINAL", expressions[motive]),
        ("CTOR_ORDINAL", expressions[ctor]),
        ("TAIL_ORDINAL", expressions[tail]),
        ("FIELDS", fields),
        ("IH_INDICES", indices),
        ("MOTIVES", "&motives" if motives == "motive_tys" else "&minors"),
        ("MOTIVE_SETS", "ms" if motives == "motive_tys" else "cs"),
    ):
        code = change(code, "@@" + name + "@@", value)
    code += "\n" + physical_prefix.project(compiler)
    return "\nmod native_builder {use super::*;verus! {\n" + code + "\n}}\n"


def attach(program, compiler):
    anchor = "pub(super) closed spec fn type_references(t:Option<Tree>)"
    program = change(program, anchor, template("builder_refs.rs.in") + "\n" + anchor)
    return program + physical_occurrence.project(compiler) + module(compiler)


def controls(verus, compiler, program, out):
    good = module(compiler)
    for name, before, after, function, message in (
        (
            "foreign_tail_family",
            "declaration: base + target_m as u32,",
            "declaration: (base + target_m as u32).wrapping_add(1),",
            "tail",
            "family_ref(",
        ),
        (
            "omit_constructor_fields",
            "for (j, &field_ty) in ctor.field_types.iter()",
            "for (j, &field_ty) in ctor.output_indices.iter()",
            "minor",
            "minor_ref(",
        ),
        (
            "lose_recursive_indices",
            "for &idx_arg in &rec.index_args",
            "for &idx_arg in &rec.arg_binders",
            "hypothesis",
            "rec_ref(",
        ),
        (
            "wrap_methods_twice",
            "for &motive_ty in motive_tys.iter()",
            "for &motive_ty in minor_tys.iter()",
            "build_recursor_type",
            "b.references(",
        ),
    ):
        verify_case(
            verus,
            out,
            name,
            change(program, good, module(compiler, (before, after))),
            message,
            module="native_builder",
            function=function,
        )
