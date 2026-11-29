import hashlib
import os
import subprocess
import tempfile
from pathlib import Path

from soundness.levels.check_equality import RUST
from soundness.levels.check_rust import replace_once, unique_match
from soundness.reduction.check_focus import slots, term_layout
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def inline_copy_adapter(body, slots_needed):
    sysroot = subprocess.check_output(["rustc", "+" + RUST, "--print", "sysroot"], text=True).strip()
    core = Path(sysroot) / "lib/rustlib/src/rust/library/core/src"
    # Verus models slice iteration. Inline the pinned std Copied wrapper on
    # shared references to Copy handles; the wrapper carries only its iterator.
    reviewed = {
        "iter/traits/iterator.rs": "6a6468cade532beaba7c8b3f0db2b3fa768a069c56b636c68fbf1b27bc7d81a0",
        "iter/adapters/copied.rs": "6328d0bcab7f4836237b4d00d28b09bde1c3e68b1de23493a1562d7d5eeda1a4",
        "option.rs": "2f248fbebf89dad9730d0488f3300c97ae720b5162b88a67f657257954d573d7",
    }
    for path, digest in reviewed.items():
        text = (core / path).read_text(encoding="utf-8")
        if hashlib.sha256(text.encode()).hexdigest() != digest:
            raise ValueError(f"Review the Copy adapter in {path}")
    body = replace_once(body, "children.iter().copied()", "children.iter()")
    get = 'next.next().expect("one child per term slot")'
    if body.count(get) != slots_needed:
        raise ValueError("Unexpected materialization of a child")
    return body.replace(get, "*" + get)


def expanded_kernel(compiler):
    # On Windows an mbx helper can outlive rustc with its stdout handle open.
    # Wait for command completion and read the finished expansion from a file.
    env = dict(os.environ, RUSTC_BOOTSTRAP="1", RUSTUP_TOOLCHAIN=RUST)
    with tempfile.TemporaryFile() as output:
        subprocess.run(
            [
                "mbx",
                "rustc",
                "-p",
                "mathematical-kernel",
                "--lib",
                "--",
                "-Zunpretty=expanded",
            ],
            env=env,
            cwd=compiler,
            stdin=subprocess.DEVNULL,
            stdout=output,
            check=True,
        )
        output.seek(0)
        return output.read().decode("utf-8").replace("\r\n", "\n")


def rebuild_body(compiler, layout):
    expanded = expanded_kernel(compiler)
    body = unique_match(expanded, r"^        pub\(crate\) fn with_children\(&self, children: &\[TermHandle\]\) -> Term \{(.*?)^        \}")
    # The excluded debug assertion checks exactly the length precondition. A
    # change to the active calculation before the iterator requires review.
    prefix, separator, match = body.partition("let mut next = children.iter().copied();")
    debug_assertion = ('if true { { match (&children.len(), &self.subterms().len()) { '
                       '(left_val, right_val) => { if !(*left_val == *right_val) { '
                       'let kind = ::core::panicking::AssertKind::Eq; '
                       '::core::panicking::assert_failed(kind, &*left_val, &*right_val, '
                       '::core::option::Option::Some(format_args!("every slot of a term takes exactly one child"))); '
                       '} } } }; };')
    if not separator or " ".join(prefix.split()) != debug_assertion:
        raise ValueError("Unsupported initializer before the child rebuilder")
    return inline_copy_adapter(separator + match, sum(map(len, layout.values())))


def check(verus, compiler, out):
    enum, layout = term_layout(compiler)
    tags = "\n".join(f"Term::{kind} {{ .. }} => {i}," for i, kind in enumerate(layout, 1))
    code = (HERE / "rebuild.rs.in").read_text(encoding="utf-8")
    for key, value in [("@@TERM@@", enum), ("@@TAGS@@", tags), ("@@SLOTS@@", slots(layout)),
                       ("@@BODY@@", rebuild_body(compiler, layout))]:
        code = replace_once(code, key, value)
    verify_case(verus, out, "rebuild", code)
    old = 'first: *next.next().expect("one child per term slot"),\n                        second:'
    new = 'second: *next.next().expect("one child per term slot"),\n                        first:'
    verify_case(verus, out, "swapped_components", replace_once(code, old, new), "postcondition not satisfied")
