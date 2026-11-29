"""Replay the public strict and relevant comparisons using their observed arena keys."""

import re
from pathlib import Path

from soundness.receiver.example import run_example
from soundness.strengthening.grant_consistency_check import check_module, module_runner

HERE = Path(__file__).parent
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
NS = "Omega.FormationTyping.CompiledStrict."


def example(report):
    source = (HERE / "StrictExample.lean.in").read_text(encoding="utf8")
    for label, marker in (("true", "@@STRICT@@"), ("false", "@@RELEVANT@@")):
        rows = re.findall(
            r"^strict carrier " + label + r"((?: [0-9]+:[0-9]+){5})$",
            report,
            re.MULTILINE,
        )
        if len(rows) != 1:
            raise ValueError("Expected the five physical handles for " + label)
        keys = [tuple(map(int, field.split(":"))) for field in rows[0].split()]
        if len(set(keys)) != 5:
            raise ValueError(
                "Expected distinct operands, carrier, redex and exposed sort"
            )
        source = source.replace(
            marker, "⟨" + ",".join(f"({slot},{gen})" for slot, gen in keys) + "⟩"
        )
    return source


def check(lean, compiler, out, module_dirs):
    run = module_runner(lean, out, module_dirs)
    check_module(
        run, "CompiledStrict", {NS + k: AXIOMS for k in ("sound", "raw_public")}, HERE
    )
    result = run_example(compiler, out, "strict_carrier")
    (out / "strict-carrier.log").write_text(result, encoding="utf8")
    status, log = run("StrictExample", example(result))
    if (
        status
        or "sorryAx" in log
        or f"'{NS}Example.comparison' depends on axioms: [{', '.join(AXIOMS)}]"
        not in log.splitlines()
    ):
        raise RuntimeError("Could not certify the public strict comparison: " + log)
    print(
        "Verified a strict comparison from its inferred carrier type and checked operands. The relevant twin declined conversion.",
        flush=True,
    )
