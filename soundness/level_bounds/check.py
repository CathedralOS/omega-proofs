"""Join the successful universe codec, normalizer and equality proofs to size bounds."""

import os
import subprocess
from pathlib import Path

from soundness.key_levels.check import prepare as level_codec
from soundness.level_substitution.check import annotated as level_mapping
from soundness.levels.check_equality import (
    RUST,
    equality_source,
    normalizer_with_valid_map,
)
from soundness.levels.check_order import check as check_order
from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def prepare(verus, compiler, out):
    out.mkdir(parents=True, exist_ok=True)
    expanded = subprocess.check_output(
        ["mbx", "rustc", "-p", "terminal-wire", "--lib", "--", "-Zunpretty=expanded"],
        cwd=compiler,
        env=dict(os.environ, RUSTC_BOOTSTRAP="1", RUSTUP_TOOLCHAIN=RUST),
        encoding="utf-8",
    )
    codec = level_codec(compiler, expanded)
    comparison = equality_source(out)
    level = unique_match(codec, r"^(pub enum Level \{.*?^\})")
    comparison = replace_once(comparison, level, "")
    check_order(verus, compiler, out / "order")
    joint_order = (out / "order/universe_order.rs").read_text(encoding="utf-8")
    normalizer = normalizer_with_valid_map()
    if not joint_order.startswith(normalizer + "\n"):
        raise ValueError(
            "The equality and order proofs no longer share the same normalizer"
        )
    order = (
        joint_order[len(normalizer) :]
        .replace("use vstd::std_specs::btree::group_btree_axioms;", "")
        .replace("use vstd::std_specs::iter::IteratorSpec;", "")
    )
    substitution = (
        "verus! {\nspec fn argument(args:"
        + level_mapping(compiler).split("spec fn argument(args:", 1)[1]
    )
    return (
        codec
        + "\n"
        + comparison
        + "\n"
        + order
        + "\n"
        + substitution
        + "\n"
        + (HERE / "bounds.rs.in").read_text(encoding="utf-8")
    )


def standard_slice_contract():
    sysroot = Path(
        subprocess.check_output(
            ["rustc", "+" + RUST, "--print", "sysroot"], text=True
        ).strip()
    )
    core = sysroot / "lib/rustlib/src/rust/library/core/src"
    raw = (core / "slice/raw.rs").read_text(encoding="utf-8")
    helper = (core / "ub_checks.rs").read_text(encoding="utf-8")
    function = unique_match(
        raw,
        r"pub const unsafe fn from_raw_parts<'a, T>\(data: \*const T, len: usize\) -> &'a \[T\] (\{.*?^\})",
    )
    for operation in [
        "size: usize = size_of::<T>()",
        "len: usize = len",
        "ub_checks::is_valid_allocation_size(size, len)",
    ]:
        if operation not in function:
            raise ValueError("Review the slice validity projection")
    predicate = unique_match(
        helper,
        r"const fn is_valid_allocation_size\(size: usize, len: usize\) -> bool (\{.*?^\})",
    )
    if (
        " ".join(predicate.split())
        != "{ let max_len = if size == 0 { usize::MAX } else { isize::MAX as usize / size }; len <= max_len }"
    ):
        raise ValueError("Review the slice allocation-size condition")


def allocation_sample(compiler, out):
    import shutil

    import verify

    scratch = out / "example"
    scratch.mkdir(exist_ok=True)
    receiver = verify.ROOT / "receiver"
    manifest = (
        (receiver / "Cargo.toml")
        .read_text(encoding="utf-8")
        .replace("../.omega/", compiler.resolve().as_posix() + "/")
    )
    (scratch / "Cargo.toml").write_text(
        manifest + '\n[[example]]\nname="level_allocation"\npath="allocation.rs"\n',
        encoding="utf-8",
    )
    shutil.copyfile(receiver / "Cargo.lock", scratch / "Cargo.lock")
    shutil.copyfile(HERE / "allocation.rs", scratch / "allocation.rs")
    observed = verify.run(
        [
            "mbx",
            "run",
            "--quiet",
            "--locked",
            "--manifest-path",
            scratch.resolve() / "Cargo.toml",
            "--target-dir",
            receiver / "target",
            "--example",
            "level_allocation",
        ],
        cwd=compiler,
    )
    (out / "allocation.log").write_text(observed, encoding="utf-8")
    if "Instantiated 4 parameters, checked 11 disjoint boxed nodes" not in observed:
        raise ValueError(observed)


def check(verus, compiler, out):
    standard_slice_contract()
    source = prepare(verus, compiler, out)
    verify_case(verus, out, "universe_bounds", source)
    for name, function, before, after, error in [
        (
            "unbounded_slice",
            "wire_bound",
            "wire(l).len() <= certificate_len, certificate_len<=isize::MAX,",
            "wire(l).len() <= certificate_len,",
            "postcondition not satisfied",
        ),
        (
            "omit_successor_shift",
            "zero_floor",
            "Level::Successor(child) => 1 + shift_depth(child),",
            "Level::Successor(child) => shift_depth(child),",
            "postcondition not satisfied",
        ),
        (
            "ignore_larger_right",
            "zero_floor",
            "Level::Maximum(left,right) => nat_max(shift_depth(left),shift_depth(right)),",
            "Level::Maximum(left,right) => shift_depth(left),",
            "postcondition not satisfied",
        ),
        (
            "one_byte_slots",
            "packed_address",
            "sorted[i-1] as int+2<=#[trigger] sorted[i]",
            "sorted[i-1] as int+1<=#[trigger] sorted[i]",
            "assertion failed",
        ),
        (
            "lose_argument_headroom",
            "substitution_floor",
            "denotation(&v,zero())<=shift_depth(l)+cap",
            "denotation(&v,zero())<=shift_depth(l)+u32::MAX as nat",
            "postcondition not satisfied",
        ),
    ]:
        path = out / (name + ".rs")
        path.write_text(replace_once(source, before, after), encoding="utf-8")
        run = subprocess.run(
            [
                verus,
                "--crate-type=lib",
                "--verify-root",
                "--verify-function",
                function,
                path,
            ],
            check=False,
            capture_output=True,
            text=True,
        )
        report = run.stdout + run.stderr
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if (
            not run.returncode
            or "0 verified, 1 errors (partial verification with `--verify-*`)"
            not in report
            or error not in report
            or "rlimit) exceeded" in report
        ):
            raise RuntimeError(f"Unexpected {name} verification:\n{report}")
    allocation_sample(compiler, out)
