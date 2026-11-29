"""Verify the normalizer and its concrete equality decision through rustc's expanded derive."""

import argparse
import hashlib
import os
import re
import subprocess
from pathlib import Path

if __package__:
    from . import check_loop, check_rust as rust
else:
    import check_loop
    import check_rust as rust


RUST = "1.100.0"
RUST_COMMIT = "0ef1bc386059596dada8fb65b50425aab2ea637a"
MAP_SHA256 = "d020835d5546b7bd959c4f9bdb6c7dbec16ee1ecc7624eb1ccb5e95e970ee354"


def normalizer_with_valid_map():
    body = check_loop.annotated()
    # The empty map is well formed according to vstd. The entry adapter must
    # preserve that invariant so that vstd's iterator specification applies.
    wf = "btree_map_wf(&form.offsets)"
    body = "use vstd::std_specs::btree::btree_map_wf;\n" + body
    body = rust.replace_once(body, "ensures final(form).constant == old(form).constant,",
        "ensures btree_map_wf(&old(form).offsets) ==> btree_map_wf(&final(form).offsets),\n"
        "        final(form).constant == old(form).constant,")
    body = rust.replace_once(body, "ensures form_under(&result, p, b)", "ensures btree_map_wf(&result.offsets), form_under(&result, p, b)")
    body = rust.replace_once(body, "loop\n            invariant", f"loop\n            invariant {wf},")
    body = rust.replace_once(body, "ensures form_under(&form, p, b)", f"ensures {wf}, form_under(&form, p, b)")
    return body


def equality_source(out):
    version = subprocess.check_output(["rustc", "+" + RUST, "-vV"], encoding="utf-8")
    if "commit-hash: " + RUST_COMMIT not in version.splitlines():
        raise ValueError("unexpected rustc revision")
    sysroot = subprocess.check_output(["rustc", "+" + RUST, "--print", "sysroot"], text=True).strip()
    std = (Path(sysroot) / "lib/rustlib/src/rust/library/alloc/src/collections/btree/map.rs").read_text(encoding="utf-8")
    if hashlib.sha256(std.encode()).hexdigest() != MAP_SHA256:
        raise ValueError("the reviewed Rust BTreeMap source changed")
    body = normalizer_with_valid_map()
    compiler = rust.ROOT / ".omega"
    env = dict(os.environ, RUSTC_BOOTSTRAP="1", RUSTUP_TOOLCHAIN=RUST)
    expanded = subprocess.check_output(
        ["mbx", "rustc", "-p", "mathematical-kernel", "--lib", "--", "-Zunpretty=expanded"],
        cwd=compiler, env=env, encoding="utf-8",
    )
    derived = rust.unique_match(expanded, r"impl ::core::cmp::PartialEq for NormalLevel\s*\{\s*#\[inline\]\s*fn eq\(&self, other: &Self\) -> bool \{\s*([^{}]+?)\s*\}\s*\}")
    derived = " ".join(derived.split())
    if derived != "self.constant == other.constant && self.offsets == other.offsets":
        raise ValueError("rustc's expanded NormalLevel comparison changed")
    decision = rust.unique_match(expanded, r"pub\(crate\) fn levels_equal\(left: &Level, right: &Level\) -> bool \{\s*([^{}]+?)\s*\}")
    if decision != "normal_form(left) == normal_form(right)":
        raise ValueError("the kernel's level equality expression changed")
    left, right = (call.removesuffix(")") + ", Ghost(p), Ghost(b))" for call in decision.split(" == "))
    impl = rust.unique_match(std, r"impl<K: PartialEq, V: PartialEq, A: AllocatorClone> PartialEq for BTreeMap<K, V, A> \{\s*fn eq\(&self, other: &BTreeMap<K, V, A>\) -> bool \{\s*([^{}]+?)\s*\}\s*\}")
    match = re.fullmatch(r"(self\.len\(\) == other\.len\(\)) && (self\.iter\(\))\.zip\(other\)\.all\(\|\(a, b\)\| (a == b)\)", impl)
    if not match:
        raise ValueError("the standard map comparison no longer has the reviewed short-circuit and iterator operations")
    borrowed = rust.unique_match(std, r"impl<'a, K, V, A: AllocatorClone> IntoIterator for &'a BTreeMap<K, V, A> \{.*?fn into_iter\(self\) -> Iter<'a, K, V> \{\s*(self\.iter\(\))\s*\}\s*\}")
    (out / "source-operations.txt").write_text(
        "\n".join((version.strip(), rust.SOURCE_BLOB, MAP_SHA256, decision, derived, impl, borrowed)) + "\n",
        encoding="utf-8",
    )
    template = (rust.HERE / "equality.rs.in").read_text(encoding="utf-8")
    for key, code in {
        "LENGTHS": match[1].replace("self.", "map."),
        "LEFT_ITER": match[2].replace("self.", "map."),
        "RIGHT_ITER": borrowed.replace("self.", "other."),
        "PAIR_EQ": match[3],
        "DERIVED_EQ": rust.replace_once(derived, "self.offsets == other.offsets", "map_equals(&self.offsets, &other.offsets)"),
        "LEVELS_EQ": f"{left}.derived_eq(&{right})",
    }.items():
        template = rust.replace_once(template, "@@" + key + "@@", code)
    if "@@" in template:
        raise ValueError("a template placeholder remains")
    return body + "\n" + template


def check(verus, out):
    version = subprocess.check_output([verus, "--version"], encoding="utf-8")
    if f"Version: {rust.VERUS}" not in (line.strip() for line in version.splitlines()):
        raise ValueError(f"expected Verus {rust.VERUS}, got {version}")
    out.mkdir(parents=True, exist_ok=True)
    code = equality_source(out)

    def run(name, source, error=None):
        file = out / (name + ".rs")
        file.write_text(source, encoding="utf-8")
        result = subprocess.run([verus, "--crate-type=lib", file], capture_output=True, text=True)
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        summary = "10 verified, 1 errors" if error else "11 verified, 0 errors"
        if f"verification results:: {summary}" not in report.splitlines():
            raise ValueError(report)
        if error and (result.returncode == 0 or error not in report):
            raise ValueError(f"expected {error} in {name}:\n{report}")
        if not error and result.returncode:
            raise ValueError(report)
        print(f"{name}: {summary}", flush=True)

    run("equality", code)
    controls = [
        ("prefix_equality", "if map.len() == other.len()", "if true", "assertion failed"),
        ("keys_only", "{ a == b };", "{ a.0 == b.0 };", "unable to prove post-condition of closure"),
        ("ignore_floor", "self.constant == other.constant && map_equals",
         "self.constant == self.constant && map_equals", "postcondition not satisfied"),
        ("compare_left_twice", ".derived_eq(&normal_form(right, Ghost(p), Ghost(b)))",
         ".derived_eq(&normal_form(left, Ghost(p), Ghost(b)))", "postcondition not satisfied"),
    ]
    for name, old, new, error in controls:
        run(name, rust.replace_once(code, old, new), error)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", default="verus")
    parser.add_argument("--out", type=Path, default=rust.HERE / "target" / "verus-equality")
    args = parser.parse_args()
    check(args.verus, args.out)
