"""Project Rust's structural equality for the certificate sharing table."""

import os
import re
import subprocess
from pathlib import Path

from soundness.importing.row_clone import clone_program
from soundness.batch.check import reviewed
from soundness.levels.check_equality import RUST
from soundness.levels.check_rust import replace_once, unique_match

HERE = Path(__file__).resolve().parent


def vector_operands(library):
    # Vec delegates to slice equality. Level has no BytewiseEq implementation,
    # so the pinned standard library uses its generic same-length element loop.
    vector = (library / "alloc/src/vec/partial_eq.rs").read_text(encoding="utf-8")
    slice_eq = (library / "core/src/slice/cmp.rs").read_text(encoding="utf-8")
    if (
        "fn eq(&self, other: &$rhs) -> bool { self[..] == other[..] }" not in vector
        or "Vec<T, A1>, Vec<U, A2>" not in vector
    ):
        raise ValueError("Review Vec equality delegation")
    compact = " ".join(re.sub(r"//[^\n]*", "", slice_eq).split())
    if (
        "let len = self.len(); if len == other.len() { unsafe { SlicePartialEq::equal_same_length(self.as_ptr(), other.as_ptr(), len) } } else { false }"
        not in compact
    ):
        raise ValueError("Review slice equality length or operand selection")
    return unique_match(
        compact,
        r"default unsafe fn equal_same_length\(lhs: \*const Self, rhs: \*const B, len: usize\) -> bool \{ for idx in 0\.\.len \{ if unsafe \{ \*(lhs|rhs)\.add\(idx\) != \*(lhs|rhs)\.add\(idx\) \} \{ return false; \} \} true \}",
    )


def row_equality(compiler, layout):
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
        env=dict(os.environ, RUSTC_BOOTSTRAP="1", RUSTUP_TOOLCHAIN=RUST),
        encoding="utf-8",
    )
    level = unique_match(
        expanded,
        r"impl PartialEq for Level \{\s*fn eq\(&self, other: &Self\) -> bool \{(.*?)^            \}",
    )
    level = replace_once(
        level,
        "loop {",
        """loop
        invariant (*self==*other)==(*current.0==*current.1 &&
            pending_equal(pending@)),
        {""",
    )
    level = replace_once(
        level,
        "pending.push((lr, rr));",
        """let ghost before=pending@;
                            pending.push((lr, rr));
                            assert(pending@.drop_last() =~= before);""",
    )
    arena = reviewed(compiler)["arena.rs"]
    handle = unique_match(
        arena,
        r"impl<T> PartialEq for Handle<T> \{\s*#\[inline\]\s*fn eq\(&self, other: &Self\) -> bool \{([^{}]+)\}",
    )

    def derived(kind):
        result = unique_match(
            expanded,
            rf"impl ::core::cmp::PartialEq for {kind} \{{\s*#\[inline\]\s*fn eq\(&self, other: &Self\) -> bool \{{(.*?)^        \}}",
        )
        for name in ("self", "other"):
            result = replace_once(
                result,
                f"::core::intrinsics::discriminant_value({name})",
                f"{name}.kind()",
            )
        return result

    sort = derived("Sort").replace(
        "__self_0 == __arg1_0", "__self_0.same_level(__arg1_0)"
    )
    sort = replace_once(
        sort, "unsafe { ::core::intrinsics::unreachable() }", "unreachable!()"
    )
    term = derived("Term")

    def project(arm):
        kind, prefix, expr = arm.group("kind", "prefix", "expr")

        def field(pair):
            i, j = pair.groups()
            if kind in layout:
                return f"__self_{i}.same_handle(__arg1_{j})"
            if kind == "Sort":
                return f"__self_{i}.same_sort(__arg1_{j})"
            if kind == "Constant" and i == "1":
                return f"same_levels(__self_{i},__arg1_{j})"
            return pair[0]

        return prefix + re.sub(r"__self_(\d+) == __arg1_(\d+)", field, expr)

    pattern = r"(?P<prefix>\(Self::(?P<kind>\w+).*?=>)\s*(?P<expr>[^,]+),"
    term = re.sub(pattern, lambda arm: project(arm) + ",", term, flags=re.DOTALL)
    kinds = [
        "Dummy",
        "Variable",
        "Sort",
        "Two",
        "TwoZero",
        "TwoOne",
        "Empty",
        "Constant",
        *layout,
    ]
    tags = "\n".join(f"Self::{kind}{{..}}=>{i}u8," for i, kind in enumerate(kinds))
    code = (
        (HERE / "canonical_key.rs.in")
        .read_text(encoding="utf-8")
        .replace("@@TAGS@@", tags)
    )
    sysroot = subprocess.check_output(
        ["rustc", "+" + RUST, "--print", "sysroot"], text=True
    ).strip()
    library = Path(sysroot) / "lib/rustlib/src/rust/library"
    left, right = vector_operands(library)
    vectors = {"lhs": "a", "rhs": "b"}
    code = replace_once(
        code, "@@VECTOR_EQUAL@@", f"{vectors[left]}[i].same_level(&{vectors[right]}[i])"
    )
    cases = []
    for kind, fields in layout.items():
        indexes = " ".join(
            f"assert(edges(self)[{i}]==edges(other)[{i}]);" for i in range(len(fields))
        )
        cases.append(
            f"(Self::{kind}{{..}},Self::{kind}{{..}})=>{{if equal {{ assert(edges(self) =~= edges(other)); }} if edges(self)==edges(other) {{ {indexes} }} }},"
        )
    code = replace_once(code, "@@PROOF_ARMS@@", "\n".join(cases))
    for name, body in (
        ("LEVEL", level),
        ("HANDLE", handle),
        ("SORT", sort),
        ("TERM", term),
    ):
        code = replace_once(code, "@@" + name + "_BODY@@", body)
    return code + "\n" + clone_program(compiler, expanded, arena, library)
