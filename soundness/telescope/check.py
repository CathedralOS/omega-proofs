import os
import re
from pathlib import Path

import verify
from soundness.levels.check_rust import replace_once, unique_match
from soundness.term_substitution.check import annotated
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def joined(compiler):
    raw = (
        compiler
        / "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/substitution.rs"
    ).read_text(encoding="utf-8")
    body = unique_match(raw, r"pub fn instantiate\(.*?\) -> TermHandle \{(.*?)^\}")
    match = re.fullmatch(
        r'let mut term = term; for \(outer, &argument\) in arguments\.iter\(\)\.enumerate\(\)\.(rev)\(\) \{ let outer = u32::try_from\(outer\)\.expect\("a telescope fits the variable index width"\); let lifted = shift\(arena, (\w+, \w+, \w+)\); term = substitute\(arena, (\w+, \w+)\); \} term',
        " ".join(body.split()),
    )
    if not match:
        raise ValueError(
            "Review the order, lift and substitution in the production telescope"
        )
    code = (HERE / "telescope.rs.in").read_text(encoding="utf-8")
    for key, value in (
        ("INDEX", "count"),
        ("SHIFT", match[2]),
        ("SUBSTITUTE", match[3]),
    ):
        code = replace_once(code, "@@" + key + "@@", value)
    return annotated(compiler) + "\n" + code


def check(lean, verus, compiler, out, sub_dir):
    out.mkdir(parents=True, exist_ok=True)
    code = joined(compiler)
    verify_case(verus, out, "telescope", code)
    for name, old, new in (
        (
            "omit_lift",
            "let lifted=shift(argument, 0, outer)",
            "let lifted=shift(argument, 0, 0)",
        ),
        ("use_first", "let argument=arguments[count]", "let argument=arguments[0]"),
        (
            "swap_substitution",
            "term=substitute(term, lifted)",
            "term=substitute(lifted, term)",
        ),
    ):
        verify_case(verus, out, name, replace_once(code, old, new), "not satisfied")
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join([str(sub_dir.resolve()), str(out.resolve())]),
    )
    verify.run(
        [
            lean,
            "-DwarningAsError=true",
            "-o",
            out.resolve() / "Plug.olean",
            sub_dir / "Plug.lean",
        ],
        env=env,
    )
    src = HERE / "Instantiation.lean"
    report = verify.run([lean, "-DwarningAsError=true", src], env=env)
    (out / "telescope-lean.log").write_text(report, encoding="utf-8")
    for name in (
        "encoded_simultaneous",
        "instantiate_eq_simultaneous",
        "instantiate_typed",
    ):
        if (
            f"'Omega.Telescope.{name}' depends on axioms: [propext, Quot.sound]"
            not in report.splitlines()
        ):
            raise ValueError(report)

    changed = out / "capture_open_argument.lean"
    lean_src = src.read_text(encoding="utf-8")
    changed.write_text(
        replace_once(lean_src, "lift a 0 xs.length", "lift a 0 0"), encoding="utf-8"
    )
    refused = verify.run(
        [lean, "-DwarningAsError=true", changed], env=env, expected=(1,)
    )
    (out / "capture_open_argument.log").write_text(refused, encoding="utf-8")
    if "case snoc" not in refused or "unsolved goals" not in refused:
        raise ValueError(refused)
