"""Project the control and binding effects of the same completed MIR path."""

import json
import re

from soundness.driver_flow import certify, root_check, scopes
from soundness.driver_flow.comparison_callbacks import callback_summary
from soundness.driver_flow.mir import only
from soundness.driver_flow.signature_mir import require


def check_verdicts(schedule, mir):
    """Check both consumers of the Boolean forwarded through ConversionScope."""
    root_check.forwarded_boolean(schedule)
    # root_protocol follows require_converted into its MIR body and pins which
    # JudgmentValue tag yields a Boolean. Its last two outputs follow true/false.
    values, _, _ = root_check.root_protocol(schedule, mir)
    require(values[-2:] == ["true", "false"], "check did not require a true comparison")
    graph = schedule.g
    expected = {
        "Check": (("deliver", "Checked"), ("pop",)),
        "Annotation": (("bind", "Annotation.0"), ("run", "Check", ("Annotation.1", "Annotation.3")), ("dispatch",)),
    }
    for frame, success in expected.items():
        guard = schedule.arm(schedule.compared_switch, "Compared", frame)
        switch = re.match(r"switchInt\(move (_\d+)\)", graph.blocks[guard][-1])
        require(switch and set(graph.edges[guard]) == {"0", "otherwise"}, f"missing {frame} verdict branch")
        operand = only(root_check.call(graph, switch[1], "JudgmentValue::require_converted"), f"{frame} verdict")
        require(graph.origin(operand) == schedule.value, f"{frame} used a different delivered verdict")
        for arm, path in (("0", (("refuse",),)), ("otherwise", success)):
            paths = schedule.segments(graph.edges[guard][arm], {}, include_errors=True)
            require(paths == {path}, f"{frame} comparison has a different {arm} outcome")


def project(schedule, mir):
    check_verdicts(schedule, mir)
    rows, profiles = certify.rules(schedule)
    scopes.check_context(schedule)
    callback = callback_summary(mir)
    paired = set()
    for source, paths in profiles.items():
        for path in paths:
            frames = tuple(certify.frame_name(event) for event in path if event[0] == "push")
            dest, tag = path[-2][:2]
            control = (source, frames, dest, tag)
            if control not in rows:
                raise ValueError(f"Unknown compiled scheduler path {control}")
            for scope in scopes.rule_literals(scopes.region(source, path), callback):
                paired.add((control, scope))
    return sorted(paired)


def render(pairs):
    lines = ",\n".join(f"  ({certify.rule_literal(rule)}, {scope})" for rule, scope in pairs)
    modes = "\n".join(f"  | {json.dumps(f)} => some .{scopes.mode(f)}" for f in sorted(certify.FRAMES))
    return f"""import RecordedScheduler
namespace Omega.DriverFlow.PairedRoutes
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def routes : List (DriverFlow.Rule × DriverScope.Rule) := [
{lines}
]

def frameMode : String → Option DriverScope.Mode
{modes}
  | _ => none

theorem compiled (p) (member : p ∈ routes) :
    p.1 ∈ Compiled.program ∧ p.2 ∈ DriverScope.Compiled.program := by
  have allRows : routes.all (fun pair => Compiled.program.contains pair.1 &&
      DriverScope.Compiled.program.contains pair.2) = true := by decide
  simpa using Bool.and_eq_true_iff.mp (List.all_eq_true.mp allRows p member)

end Omega.DriverFlow.PairedRoutes
"""
