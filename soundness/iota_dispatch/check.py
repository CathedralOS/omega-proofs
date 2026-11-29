"""Check the recursor dispatch of weak-head normalization at the compiler pin."""

import argparse
import re
import subprocess
from pathlib import Path

from soundness.levels.check_rust import replace_once, unique_match
from soundness.reduction.check_focus import KERNEL
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def build(compiler):
    induct = (compiler / KERNEL / "inductive.rs").read_text(encoding="utf-8")
    conv = (compiler / KERNEL / "conversion.rs").read_text(encoding="utf-8")
    total = unique_match(induct, r"fn total_args\(&self\) -> usize \{\s*([^\n]+)\s*\}")
    unwind = unique_match(
        induct, r"fn unwind_app\(.*?\) -> \(TermHandle, Vec<TermHandle>\) \{(.*?)^\}"
    )
    push, nxt = re.search(
        r"while let Term::Apply \{ function, argument \} = arena.get\(term\) \{\s*(args.push\(\w+\);)\s*(term = \w+;)",
        unwind,
    ).groups()
    match = unique_match(
        induct,
        r"fn match_constructor\(.*?-> Option<\(usize, Vec<TermHandle>\)> \{(.*?)^\}",
    )
    match = match.replace(
        "args[cinfo.num_params..].to_vec()", "copy_tail(&args,cinfo.num_params)"
    )
    guard = unique_match(
        conv,
        r"\.all\(\|&\(parent, slot\)\| \{\s*(slot == 0 && matches!\(arena.node\(parent\), Term::Apply \{ \.\. \}\))\s*\}\)",
    )
    test, advance = re.search(
        r"if let Term::Apply \{ function, \.\. \} = arena.get\(frames\[i\].0\)\s*&& (.*?)\s*\{\s*(expected_fn = frames\[i\].0;)",
        conv,
        re.DOTALL,
    ).groups()
    p = unique_match(conv, r"\s+(rec_args.push\(argument\);)")
    from soundness.levels.check_rust import reviewed_source

    level_enum = unique_match(
        reviewed_source(compiler), r"^(pub enum Level \{.*?^\})"
    ).replace("pub enum", "enum")
    vals = {
        "LEVEL_ENUM": level_enum,
        "TOTAL": total,
        "PUSH": push,
        "NEXT": nxt,
        "MATCH": match,
        "IS_APP": guard.replace("arena.node", "arena.get"),
        "EXPECTED": test,
        "ADVANCE": advance,
        "ARG_PUSH": p,
    }
    code = (HERE / "dispatch.rs.in").read_text(encoding="utf-8")
    for k, v in vals.items():
        code = replace_once(code, "@@" + k + "@@", v)
    caller = (HERE / "caller.rs.in").read_text(encoding="utf-8")
    section = unique_match(
        conv,
        r"else if let Some\(recursor\) = signature.get_recursor\(index\) \{(.*?)^                    \} else",
    )
    depth, lev = re.search(r"if ([^\n]+)\s*&& ([^\n]+)\s*&& frames", section).groups()
    major = unique_match(section, r"\} = arena.get\((frames\[.*?\]\.0)\)\s*else")
    normalize = unique_match(
        section, r"let major_whnf = (weak_head_normalize_retaining\(.*?\))\?;"
    )
    ctor = unique_match(
        section,
        r"if let Some\(\(ctor_index, ctor_fields\)\) =\s*super::inductive::(match_constructor\(.*?\))",
    )
    plen = unique_match(section, r"let prefix_len =\s*([^;]+);")
    red = unique_match(
        section, r"current = super::inductive::(reduce_recursor\(.*?\))\?;"
    )
    consume = unique_match(
        conv, r"fn consume\(&mut self\) -> Result<\(\), CoreError> \{(.*?)^    \}"
    ).replace("CoreError::", "Error::")
    for k, v in {
        "DEPTH": depth,
        "LEVELS": lev,
        "MAJOR": major,
        "NORMALIZE": normalize,
        "MATCH_CTOR": ctor,
        "PREFIX_LEN": plen,
        "REDUCE": red[:-1] + "trace)",
        "CONSUME": consume,
    }.items():
        caller = replace_once(caller, "@@" + k + "@@", v)
    head = unique_match(
        conv, r"let index = declaration;(.*?)let needed = recursor.total_args\(\);"
    )
    control = re.sub(r"\s+", "", head)
    # All four exit choices precede frame inspection, in the same order as the Rust branch.
    gates = [
        "letSome(declaration)=signature.get(index)else{returnErr(CoreError::UnknownDeclaration",
        "ifretained(index){break;}",
        "ifletSome(body)=declaration.body{budget.consume()?;",
        "}elseifletSome(recursor)=signature.get_recursor(index){",
    ]
    if not all(x in control for x in gates) or sorted(
        control.index(x) for x in gates
    ) != [control.index(x) for x in gates]:
        raise ValueError("Review constant-head dispatch")
    return (
        code + "\n" + caller + "\n" + (HERE / "head.rs.in").read_text(encoding="utf-8")
    )


BLOBS = {
    "conversion.rs": "06cc1e6df24b6b85cf3d4898899836bc62d2b107",
    "inductive.rs": "177445a1803275878c50431b3b83aeb53864743c",
    "signature.rs": "3e79e7eb1e5c432b467c3dc456dc9bc4522cc1a1",
}


def pinned(compiler, verus):
    from soundness.levels.check_rust import VERUS

    version = subprocess.check_output([verus, "--version"], text=True)
    if f"Version: {VERUS}" not in [l.strip() for l in version.splitlines()]:
        raise ValueError("Expected pinned Verus")

    def git(*args):
        return subprocess.check_output(
            ["git", "-C", compiler, *args], text=True
        ).strip()

    rev = (ROOT / "omega-revision").read_text().strip()
    if git("rev-parse", "HEAD") != rev:
        raise ValueError("Expected pinned Omega")
    for name, blob in BLOBS.items():
        path = (KERNEL / name).as_posix()
        if (
            git("rev-parse", rev + ":" + path) != blob
            or git("hash-object", "--path", path, path) != blob
        ):
            raise ValueError(f"Review change in {name}")


def public(compiler, out):
    import shutil

    import verify

    receiver = ROOT / "receiver"
    sandbox = out / "public"
    sandbox.mkdir(parents=True, exist_ok=True)
    manifest = (
        (receiver / "Cargo.toml")
        .read_text(encoding="utf-8")
        .replace("../.omega/", compiler.resolve().as_posix() + "/")
    )
    (sandbox / "Cargo.toml").write_text(
        manifest + '\n[[example]]\nname="iota_dispatch"\npath="cases.rs"\n',
        encoding="utf-8",
    )
    shutil.copyfile(receiver / "Cargo.lock", sandbox / "Cargo.lock")
    shutil.copyfile(HERE / "cases.rs", sandbox / "cases.rs")
    result = verify.run(
        [
            "mbx",
            "run",
            "--quiet",
            "--locked",
            "--manifest-path",
            sandbox.resolve() / "Cargo.toml",
            "--target-dir",
            receiver / "target",
            "--example",
            "iota_dispatch",
        ],
        cwd=compiler,
    )
    (out / "public.log").write_text(result, encoding="utf-8")
    if "wrong family, arities, and retained head" not in result:
        raise ValueError(result)


def check(verus, compiler, out):
    pinned(compiler, verus)
    code = build(compiler)
    verify_case(verus, out, "dispatch", code)
    controls = [
        (
            "unfold_retained",
            "if retained(policy,index) {return HeadAction::Retained;}",
            "if false {return HeadAction::Retained;}",
            "postcondition not satisfied",
        ),
        (
            "accept_projection_slot",
            "slot == 0 && matches!(arena.get(parent), Term::Apply { .. })",
            "slot == 0",
            "invariant not satisfied",
        ),
        (
            "ignore_level_arity",
            "levels.len() == recursor.inductive_level_arity as usize + 1",
            "true",
            "postcondition not satisfied",
        ),
        (
            "normalize_first_argument",
            "arena.get(frames[frames.len() - needed].0)",
            "arena.get(frames[frames.len() - 1].0)",
            "assertion failed",
        ),
        (
            "match_original_major",
            "arena, signature, recursor, major_whnf,",
            "arena, signature, recursor, major,",
            "postcondition not satisfied",
        ),
        (
            "ignore_family",
            "cinfo.inductive != recursor.inductive || args.len() !=",
            "args.len() !=",
            "postcondition not satisfied",
        ),
        (
            "accept_extra_fields",
            "args.len() != cinfo.num_params + cinfo.num_fields",
            "args.len() < cinfo.num_params + cinfo.num_fields",
            "postcondition not satisfied",
        ),
        (
            "wrong_constructor_ordinal",
            "Some((cinfo.constructor_index, copy_tail",
            "Some((0, copy_tail",
            "postcondition not satisfied",
        ),
        (
            "retain_uniform_params",
            "copy_tail(&args,cinfo.num_params)",
            "copy_tail(&args,0)",
            "postcondition not satisfied",
        ),
        (
            "reuse_stale_prefix",
            "if function == expected_fn =>",
            "if true =>",
            "invariant not satisfied",
        ),
        (
            "pop_wrong_argument",
            "rec_args.push(argument);",
            "rec_args.push(parent);",
            "assertion failed",
        ),
        ("ignore_iota_budget", "budget.consume()?;", "", "postcondition not satisfied"),
        (
            "send_fields_as_arguments",
            "&rec_args,",
            "&ctor_fields,",
            "postcondition not satisfied",
        ),
    ]
    for name, original, changed, error in controls:
        verify_case(verus, out, name, replace_once(code, original, changed), error)
    public(compiler, out)
    print(
        f"Recursor dispatch and constructor recognition passed. Verus refused {len(controls)} mutations; the public kernel passed ordered, stuck, budget and prefix controls.",
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--verus", default="verus")
    p.add_argument("--out", type=Path, default=ROOT / ".out/iota_dispatch")
    opts = p.parse_args()
    check(opts.verus, ROOT / ".omega", opts.out)
