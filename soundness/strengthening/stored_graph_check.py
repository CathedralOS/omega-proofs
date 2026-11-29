"""Check scoped reconstruction and the grant result for the original input rows."""

import re
from pathlib import Path


def check_graph(run):
    source = Path(__file__).with_name("StoredGraph.lean").read_text(encoding="utf8")
    status, report = run("StoredGraph", source)
    if status or "sorryAx" in report:
        raise RuntimeError(report)
    for theorem in (
        "read_exact",
        "decl_exact",
        "signature_complete",
        "reconstruct_source",
        "reconstruct_complete",
        "reconstructed_bottom_needs_grant",
        "reconstructed_convertible_needs_grant",
    ):
        name = f"Omega.Strengthening.StoredGraph.{theorem}"
        match = re.findall(
            rf"^'{re.escape(name)}' depends on axioms: \[([^\]]*)\]$",
            report,
            re.MULTILINE,
        )
        expected = ["propext", "Quot.sound"]
        if theorem != "reconstruct_source":
            expected.insert(1, "Classical.choice")
        if len(match) != 1 or [a.strip() for a in match[0].split(",")] != expected:
            raise RuntimeError(f"Unexpected axiom report for {theorem}:\n{report}")

    for name, old, new, target in (
        (
            "ReadPiAsLambda",
            "return .pi (← readTerm",
            "return .lam (← readTerm",
            "read_sound",
        ),
        (
            "EraseDefinition",
            "| some h => return ⟨ty,some (← readTerm g g.size 0 h)⟩",
            "| some _ => return ⟨ty,none⟩",
            "decl_exact",
        ),
    ):
        if source.count(old) != 1:
            raise ValueError(f"Expected one {name} mutation")
        status, report = run(name, source.replace(old, new))
        start = source.index(f"theorem {target} ")
        last = source.index("\n\n", start)
        first_line = source.count("\n", 0, start) + 1
        last_line = source.count("\n", 0, last) + 1
        if not status or not any(
            f"{name}.lean:{line}:" in report
            for line in range(first_line, last_line + 1)
        ):
            raise RuntimeError(f"Expected {name} to fail inside {target}:\n{report}")
