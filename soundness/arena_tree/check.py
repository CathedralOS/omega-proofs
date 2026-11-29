"""Check finite ordered tree interpretation of the production generational term store."""

import re
from pathlib import Path

from soundness.arena.check import store_code
from soundness.levels.check_rust import replace_once, reviewed_source, unique_match
from soundness.reduction.check_focus import term_layout

HERE = Path(__file__).resolve().parent


def expanded_edges(compiler, layout):
    import os
    import subprocess

    from soundness.levels.check_equality import RUST
    from soundness.structural.check import children_from_expansion

    env = dict(os.environ, RUSTUP_TOOLCHAIN=RUST, RUSTC_BOOTSTRAP="1")
    expanded = subprocess.check_output(
        [
            "mbx",
            "rustc",
            "-p",
            "mathematical-kernel",
            "--lib",
            "--",
            "-Zunpretty=expanded",
        ],
        cwd=compiler,
        env=env,
        encoding="utf-8",
    )
    children_from_expansion(expanded, layout)
    body = unique_match(
        expanded,
        r"^        pub\(crate\) fn subterms\(&self\) -> Subterms \{(.*?)^        \}",
    )
    arms = re.findall(
        r"Term::(\w+)\s*\{\s*([\w,\s]+)\}\s*=>\s*slots\.extend\(\[(.*?)\]\),",
        body,
        re.DOTALL,
    )
    return "\n".join(
        f"Term::{k}{{{fields.strip()}}}=>vec![{values}]," for k, fields, values in arms
    )


def child_layout(rust):
    """Return the ordered physical fields and binder counts of each compound row."""
    layout = unique_match(rust, r"\nterm_layout! \{(.*?)\n\}")
    return [(kind, re.findall(r"(\w+): (\d+)", fields))
            for kind, fields in re.findall(r"(\w+) \{ ([^\n}]+) \}", layout)]


def model(compiler):
    code = store_code(compiler)
    for old, new in [
        ("items:Vec<u64>", "items:Vec<Term>"),
        ("Option<&u64>", "Option<&Term>"),
        ("item:u64", "item:Term"),
        ("term:u64", "term:Term"),
        (
            "ensures final(self).terms.live(h),",
            "ensures !old(self).terms.live(h),final(self).terms.live(h),",
        ),
    ]:
        code = replace_once(code, old, new)
    rust = reviewed_source(compiler)
    compound = []
    edges = []
    for i, (kind, pairs) in enumerate(child_layout(rust)):
        names = ",".join(f for f, _ in pairs)
        values = ",".join(f"(*{f},{n}u32)" for f, n in pairs)
        edges.append(f"Term::{kind}{{{names}}}=>seq![{values}],")
        compound.append(f"Term::{kind}{{..}}=>Label::Compound({i}),")
    term, kinds = term_layout(compiler)
    if len(compound) != len(kinds) or len(kinds) != 18:
        raise ValueError("Review child layout")
    if "const MAX_SUBTERMS: usize = 4;" not in rust:
        raise ValueError("Review maximum child count")
    template = (HERE / "tree.rs.in").read_text()
    for k, v in {
        "LEVEL": unique_match(rust, r"^(pub enum Level \{.*?^\})"),
        "SORT": unique_match(rust, r"^(pub enum Sort \{.*?^\})"),
        "MATCH_VARIANTS": "\n".join(
            f"(Term::{k}{{..}},Term::{k}{{..}})=>{{"
            + "".join(f"assert(edges(a)[{i}]==edges(b)[{i}]);" for i in range(len(fs)))
            + "},"
            for k, fs in kinds.items()
        )
        + "\n_=>{},",
        "TERM": term,
        "ORDERED": expanded_edges(compiler, kinds),
        "TRY_NODE": unique_match(
            rust,
            r"fn try_node\(&self, handle: TermHandle\) -> Option<&Term> \{\s*(self\.terms\.try_get\(handle\))\s*\}",
        ).replace("handle", "h"),
        "COMPOUNDS": "\n".join(compound),
        "EDGES": "\n".join(edges),
    }.items():
        template = replace_once(template, "@@" + k + "@@", v)
    return code + "\n" + template.replace("pub enum", "enum")


def run_public(compiler, out, filename, companions=()):
    import shutil

    import verify

    sandbox = out / "public"
    sandbox.mkdir(exist_ok=True, parents=True)
    base = compiler.resolve() / "source-rust"
    manifest = f"""[package]
name="arena-tree-check"
version="0.1.0"
edition="2024"
publish=false
[dependencies]
arena={{ path="{(base / "foundation/arena").as_posix()}" }}
mathematical-kernel={{ path="{(base / "subsystems/compiler/psi/semantics/proofs/mathematical").as_posix()}" }}
[[example]]
name="trees"
path="{filename}"
"""
    (sandbox / "Cargo.toml").write_text(manifest, encoding="utf-8")
    for file in (filename, *companions):
        shutil.copyfile(HERE / file, sandbox / file)
    output = verify.run(
        [
            "mbx",
            "run",
            "--offline",
            "--quiet",
            "--manifest-path",
            sandbox.resolve() / "Cargo.toml",
            "--target-dir",
            HERE.parents[1] / "receiver/target",
            "--example",
            "trees",
        ],
        cwd=compiler,
    )
    (out / "public.log").write_text(output, encoding="utf-8")
    return output


def public_case(compiler, out):
    output = run_public(compiler, out, "cases.rs")
    if (
        "stale generation and Dummy have no tree" not in output
        or "normalizing rebuilt the saved application and then reused its exact handle"
        not in output
    ):
        raise RuntimeError(output)


def check(verus, compiler, out):
    import subprocess

    from soundness.levels.check_rust import VERUS
    from soundness.verus_run import verify_case

    version = subprocess.check_output([verus, "--version"], text=True)
    if f"Version: {VERUS}" not in [line.strip() for line in version.splitlines()]:
        raise ValueError("Expected pinned Verus")
    if compiler.resolve() != (HERE.parents[1] / ".omega").resolve():
        raise ValueError("Expected pinned Omega checkout")
    code = model(compiler)
    verify_case(verus, out, "trees", code)
    from soundness.arena_tree import head_rebuild
    from soundness.arena_tree.ordinary_readback import check_physical_readback

    head_rebuild.check(verus, compiler, out, code)
    check_physical_readback(verus, out, code)
    controls = [
        (
            "reuse_wrong_generation",
            "Handle::from_parts(arena_index, self.slot_metadata().generations[index])",
            "Handle::from_parts(arena_index, self.fresh_generation)",
            "postcondition not satisfied",
        ),
        (
            "discard_universe_vector",
            "Label::Global(*declaration,levels@)",
            "Label::Global(*declaration,seq![])",
            "postcondition not satisfied",
        ),
        (
            "reverse_pi_slots",
            "=>vec![(*domain, 0), (*codomain, 1)],",
            "=>vec![(*codomain, 0), (*domain, 1)],",
            "postcondition not satisfied",
        ),
        (
            "drop_binder_count",
            "=>vec![(*domain, 0), (*codomain, 1)],",
            "=>vec![(*domain, 0), (*codomain, 0)],",
            "postcondition not satisfied",
        ),
        (
            "accept_dummy_input",
            "!(r is Dummy), forall|i:int|",
            "true, forall|i:int|",
            "precondition not satisfied",
        ),
        (
            "allow_dangling_child",
            "!(r is Dummy), forall|i:int| 0<=i<edges(&r).len() ==> #[trigger] known(&old(self).terms,edges(&r)[i].0),",
            "!(r is Dummy),",
            "precondition not satisfied",
        ),
    ]
    for name, old, new, diagnostic in controls:
        if name == "reverse_pi_slots" or name == "drop_binder_count":
            # Pi and Sigma have the same field names and binder counts.
            old = "Term::Pi{domain, codomain}" + old
            new = "Term::Pi{domain, codomain}" + new
        verify_case(verus, out, name, replace_once(code, old, new), diagnostic)
    public_case(compiler, out)
    print(
        f"Generational arena insertion preserved finite unfolded terms. Verus refused {len(controls)} arena mutations, "
        "three ordinary row mutations and three application reconstruction mutations. "
        "Public append, reuse, dangling-child and application reconstruction cases passed.",
        flush=True,
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus")
    parser.add_argument("--out", type=Path, default=HERE.parents[1] / ".out/arena_tree")
    args = parser.parse_args()
    check(args.verus, HERE.parents[1] / ".omega", args.out)
