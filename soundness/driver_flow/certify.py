"""Produce the return-channel rules for the entire compiled scheduler."""

import json
import re

from soundness.driver_flow.envelope import check_exits, check_stack, require


INFER, CHECK, CONVERT = "inferred", "checked", "converted"
OPS = {
    "ReusedInference": INFER,
    "Infer": INFER,
    "Check": CHECK,
    "CheckFormed": CHECK,
    "CheckConversion": CONVERT,
    "Convert": CONVERT,
}

# A frame describes the subjudgment it consumes and the parent it can finish.
# Conversion work is permitted to consume either a synthesized or compared
# value. The callback owns its more precise, work-specific input contract.
FRAME_GROUPS = {
    (
        INFER,
        INFER,
    ): "RememberInference IdentityProof IdentityMotiveDomain MotiveType MotiveDomain BoxScrutinee SquashScrutinee SquashTarget IdentityDomain LayerDomain EmptyTarget FormationDomain FormationCodomain Layer LambdaDomain LambdaBody PairFirst PairSecond ApplyFunction ApplyArgument ApplyDomain Projection",
    (
        CHECK,
        INFER,
    ): "IdentityEndpoint IdentityBase CaseScrutinee CaseZero ReturnApplication IdentityLeft IdentityRight ReflexivityValue LayerIntroduction ReturnType ApplyPair",
    (
        CONVERT,
        INFER,
    ): "Compared.Endpoint Compared.IdentityMotive Compared.Motive Compared.Argument",
    (INFER, CHECK): "CheckExpected CheckActual CheckLambdaDomain",
    (CHECK, CHECK): "CheckScope CheckPairSecond CheckLambdaAnnotation",
    (CONVERT, CHECK): "Compared.Annotation Compared.Check",
    (INFER, CONVERT): "ConversionType",
    (CHECK, CONVERT): "ConversionLeft ConversionRight",
    (CONVERT, CONVERT): "ConversionScope",
    (None, CONVERT): "Conversion",
}
FRAMES = {name: pair for pair, names in FRAME_GROUPS.items() for name in names.split()}


def frame_name(event):
    _, tag, fields = event
    if tag == "Compared":
        m = re.match(r"Compared::(\w+)\(", fields[0])
        require(m is not None, "pushed comparison lost its continuation")
        return "Compared." + m[1]
    return tag


def rules(s):
    check_stack(s)
    check_exits(s)
    require(set(s.variants["Operation"]) == OPS.keys(), "unclassified operation")
    frames = set(s.variants["Pending"]) - {"Compared"} | {
        "Compared." + n for n in s.variants["Compared"]
    }
    require(frames == FRAMES.keys(), "unclassified continuation")
    # The cache prelude runs before the operation match on every outer iteration.
    pre = {}
    for op in OPS:
        pre[op] = s.segments(s.outer, {s.outer: s.arm(s.outer, "Operation", op)}, True)
        if op != "Infer":
            require(pre[op] == {()}, "cache prelude changed a non-inference operation")
    infer_pre = pre["Infer"]
    require(
        len(infer_pre) == 2 and all(len(p) == 1 for p in infer_pre),
        "unexpected inference cache path",
    )
    (cache_hit,) = [p for p in infer_pre if p[0][:2] == ("run", "ReusedInference")]
    (cache_miss,) = [p for p in infer_pre if p[0][:2] == ("push", "RememberInference")]
    require(
        cache_hit[0][2] == ("Some.0",) and cache_miss[0][2][-1] == "Infer.0",
        "incorrect cache operands",
    )
    rows = set()
    profiles = {}

    def add(src, paths):
        require(bool(paths), "no scheduler paths from " + src)
        profiles[src] = paths
        for path in paths:
            pushed = tuple(frame_name(x) for x in path if x[0] == "push")
            transfers = [x for x in path if x[0] in {"run", "deliver"}]
            require(
                len(transfers) == 1 and transfers[0] == path[-2],
                "unaccounted transfer: " + str(path),
            )
            transfer = transfers[0]
            dest, tag = transfer[:2]
            require(
                path[-1] == (("dispatch",) if dest == "run" else ("pop",)),
                "transfer uses wrong loop",
            )
            if src in FRAMES:
                expected = FRAMES[src][0]
                received = [x[1] for x in path if x[0] == "require"]
                require(
                    received == ([expected] if expected else []),
                    "wrong incoming channel at " + src,
                )
                if expected is None:
                    require(
                        path.count(("resume",)) == 1,
                        "missing conversion resume callback",
                    )
            rows.add((src, pushed, dest, tag))

    for op in OPS:
        if op == "Infer":
            paths = {cache_miss + p for p in s.dispatch(op)} | s.dispatch(
                "ReusedInference"
            )
        else:
            paths = s.dispatch(op)
        add("op." + op, paths)
    for name in sorted(frames):
        base, _, comp = name.partition(".")
        add(name, s.resume(base, comp or None))
    return sorted(rows), profiles


def frame_literal(name):
    incoming, out = FRAMES[name]
    inp = "none" if incoming is None else "some ." + incoming
    return f"⟨{json.dumps(name)}, {inp}, .{out}⟩"


def rule_literal(row):
    source, pushed, dest, tag = row
    if source.startswith("op."):
        op = source[3:]
        src = f".op {json.dumps(op)} .{OPS[op]}"
    else:
        src = ".frame " + frame_literal(source)
    frames = ", ".join(frame_literal(f) for f in pushed)
    point = (
        f".run {json.dumps(tag)} .{OPS[tag]}"
        if dest == "run"
        else ".delivered ." + tag.lower()
    )
    return f"⟨{src}, [{frames}], {point}⟩"


def lean_rules(rows):
    lines = ["  " + rule_literal(row) for row in rows]
    return (
        """import Scheduler
namespace Omega.DriverFlow.Compiled
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def program : List Rule := [
"""
        + ",\n".join(lines)
        + """
]

private theorem all_balanced : program.all Rule.balanced = true := by decide
theorem program_checked (r : Rule) (h : r ∈ program) : r.balanced = true :=
  (List.all_eq_true.mp all_balanced) r h
theorem returned (run : Run program (.run name root, []) (.delivered k, [])) : k = root :=
  returned_kind program_checked run
theorem resumed (run : Run program (.run name root, []) (.delivered k, f :: tail)) :
    f.accepts k = true := receiver_kind program_checked run
#print axioms returned
#print axioms resumed
end Omega.DriverFlow.Compiled
"""
    )
