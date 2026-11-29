"""Project the raw variable, telescope and protected-binder operations used by iota."""

import subprocess
from pathlib import Path

from soundness.conversion.check import one, require
from soundness.iota_hypothesis.check import wrapped_body

TEMPLATE = Path(__file__).with_name("RawInstantiation.lean.in")
RUST = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/substitution.rs"
BLOB = "32583cc7906d9acba8db65700d748d373631adf2"


def substitution_source(compiler):
    for args in (["rev-parse", "HEAD:" + RUST], ["hash-object", "--path", RUST, RUST]):
        if subprocess.check_output(["git", "-C", compiler, *args], text=True).strip() != BLOB:
            raise ValueError("Review the Rust telescope and variable substitution")
    return (compiler / RUST).read_text(encoding="utf8")


def project(inductive, substitution):
    wrapped = wrapped_body(inductive)
    telescope = " ".join(one(substitution, r"pub fn instantiate\(.*?-> TermHandle \{(.*?)^\}").split())
    outer = one(
        telescope,
        r"^let mut term = term; for \(outer, &argument\) in arguments.iter\(\).enumerate\(\)\.rev\(\) \{ "
        r'let outer = u32::try_from\(outer\).expect\("a telescope fits the variable index width"\); '
        r"let lifted = shift\(arena, argument, 0, (outer|0)\); term = substitute\(arena, term, lifted\); \} term$",
    )
    leaf = " ".join(substitution.split())
    local = one(
        leaf,
        r"\(Self::Substitute \{ argument \}, Term::Variable\(index\)\) => match index.cmp\(&scope\) \{ "
        r"std::cmp::Ordering::Equal => Ok\(shift\(arena, argument, 0, (scope|0)\)\), "
        r"std::cmp::Ordering::Greater => \{ let index = index - 1; Ok\(arena.insert\(Term::Variable\(index\)\)\) \} "
        r"std::cmp::Ordering::Less => Ok\(term\), \},",
    )
    require(substitution, "remap(arena, body, 0, Remapping::Substitute { argument })")
    code = TEMPLATE.read_text(encoding="utf8")
    for tag, value in {
        "OUTER_SHIFT": {"outer": "rest.length", "0": "0"}[outer],
        "LOCAL_SHIFT": {"scope": "r", "0": "0"}[local],
        "BODY": {"wrapped": "t", "dummy": "dummy"}[wrapped],
    }.items():
        code = code.replace("@@" + tag + "@@", value)
    return code
