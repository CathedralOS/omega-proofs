"""Translate the represented variable result from the physical inference proof."""

from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def module(source):
    contract = source[source.index("    ensures r matches Ok"):source.index("\n{", source.index("    ensures r matches Ok"))]
    spec = "".join(contract.split())
    pattern = (
        r"ensuresrmatchesOk\(out\)==>index<u32::MAX&&index<bindings.len\(\)&&known\(&final\(s\).terms,out\)"
        r"&&keeps_ordinary\(&old\(s\).terms,&final\(s\).terms\)"
        r"&&fits\(annotation,Action::Lift\(\(index\+(\d+)\)asnat\),(\d+)\)"
        r"&&follows\(&final\(s\).terms,out,map_raw\(annotation,Action::Lift\(\(index\+\1\)asnat\),\2\)\)"
    )
    match = re.fullmatch(pattern, spec)
    if not match:
        raise ValueError("Review the shift amount and cutoff in the physical variable result")
    return ("import BetaReadback\nnamespace Omega.Strengthening.Runtime.VariableWrites\n"
            f"def returnedTree (index : Nat) (raw : Tree) := shift {match[2]} (index+{match[1]}) raw\n"
            "end Omega.Strengthening.Runtime.VariableWrites\n")


def prepare(run):
    source = (HERE / "variable_result.rs.in").read_text(encoding="utf8")
    code = module(source)
    status, log = run("VariableLift", code)
    if status:
        raise RuntimeError(log)
    return source


def reject_distance(run, source, theorem):
    incorrect = module(source.replace("Action::Lift((index+1) as nat)", "Action::Lift((index+0) as nat)"))
    anchor = "namespace Omega.Strengthening.Runtime.VariableWrites"
    program = theorem.replace("import VariableLift", "import BetaReadback").replace(
        anchor, incorrect.removeprefix("import BetaReadback\n") + "\n" + anchor, 1)
    start = program[:program.index("theorem variable_write ")].count("\n") + 1
    end = program[:program.index("-- The observation and stored context")].count("\n") + 1
    status, log = run("OmitCrossedBinder", program)
    if not status or not any(f".lean:{i}:" in log for i in range(start, end)):
        raise RuntimeError("Wrong shift accepted at the fresh writer: " + log)
