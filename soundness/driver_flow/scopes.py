"""Identify physical binding saves, mutations and restores in compiled loop paths."""

import re
from itertools import product

from soundness.driver_flow.certify import frame_name
from soundness.driver_flow.envelope import require

SAVED = {
    "CheckScope": 0,
    "ConversionScope": 0,
    "CheckPairSecond": 3,
    "FormationCodomain": 3,
    "LambdaBody": 1,
    "IdentityMotiveDomain": 4,
    "Compared.IdentityMotive": 4,
}
GUARDED = {
    "Conversion",
    "Compared.Annotation",
    "CheckLambdaDomain",
    "CheckLambdaAnnotation",
}


def mode(name):
    return "saved" if name in SAVED else "guarded" if name in GUARDED else "plain"


def check_context(s):
    g = s.g
    ctx = s.context
    clone = g.find(f"{ctx} = <typing::Context as Clone>::clone(")
    require(clone == 0, "driver does not clone its context at entry")
    for pc in g.normal:
        for line in g.blocks[pc]:
            if not re.search(rf"\b{ctx}\b", line) or line.startswith(
                ("Storage", "drop(")
            ):
                continue
            if pc == clone and line.startswith(
                ctx + " = <typing::Context as Clone>::clone("
            ):
                arg = re.search(r"::clone\(move (_\d+)\)", line)[1]
                require(g.origin(arg) == "_2", "wrong source context")
                continue
            if re.fullmatch(rf"_\d+ = &{ctx};", line) or line.endswith(
                " = &" + s.binding_place + ";"
            ):
                continue
            m = re.fullmatch(r"(_\d+) = &mut (.*);", line)
            require(
                m is not None and m[2] in {ctx, s.binding_place},
                "unclassified binding access: " + line,
            )
            alias = m[1]
            uses = [
                x
                for b in g.normal
                for x in g.blocks[b]
                if re.search(rf"\b{alias}\b", x)
                and x != line
                and not x.startswith("Storage")
            ]
            require(len(uses) == 1, "mutable context reference escapes")
            if m[2] == ctx:
                reborrow = re.fullmatch(rf"(_\d+) = &mut \(\*{alias}\);", uses[0])
                require(reborrow is not None, "unexpected mutable context reborrow")
                inner = reborrow[1]
                calls = [
                    x
                    for b in g.normal
                    for x in g.blocks[b]
                    if re.search(rf"\b{inner}\b", x)
                    and x != uses[0]
                    and not x.startswith("Storage")
                ]
                require(
                    len(calls) == 1
                    and ("resume",) in s.events[pc]
                    and re.fullmatch(
                        rf"_\d+ = comparison::Work::<'_>::resume\(move _\d+, move _\d+, move {inner}, move _\d+, move _\d+\) -> \[.*\];",
                        calls[0],
                    ),
                    "unexpected mutable context callback",
                )
            else:
                require(
                    re.search(
                        rf"Vec::<Handle<Term>>::(?:push|truncate)\(move {alias},",
                        uses[0],
                    ),
                    "unexpected binder vector mutation",
                )


def region(source, path):
    src = None if source.startswith("op.") else mode(source)
    changes = [
        e for e in path if e[0] in {"save", "bind", "push", "truncate", "resume"}
    ]
    if source == "IdentityMotiveDomain":
        require(
            len(changes) == 1
            and frame_name(changes[0]) == "Compared.IdentityMotive"
            and changes[0][2][0].endswith(",IdentityMotiveDomain.4)"),
            "identity motive lost its saved prefix",
        )
        return src, True, ()
    if src == "saved":
        variant = source.removeprefix("Compared.")
        require(
            changes and changes.pop(0) == ("truncate", f"{variant}.{SAVED[source]}"),
            f"{source} can resume without truncating at its own saved prefix",
        )
    actions = []
    snapshot = None
    for event in changes:
        name = event[0]
        if name == "save":
            require(snapshot is None, "overwritten scope snapshot")
            snapshot = event[1]
            # Within this single segment there is no pop or suspension before
            # insertion. The logical slot can therefore be placed at the read.
            actions.append("saved")
        elif name == "push":
            f = frame_name(event)
            kind = mode(f)
            if kind == "saved":
                require(
                    snapshot is not None and event[2][SAVED[f]] == snapshot,
                    "frame holds the wrong saved length",
                )
                snapshot = None
            else:
                require(
                    snapshot is None,
                    "another physical frame intervenes before saving the prefix",
                )
                actions.append(kind)
        elif name in {"bind", "resume"}:
            require(
                name != "resume" or snapshot is None,
                "callback intervenes before saving its guard",
            )
            actions.append(name)
        else:
            raise ValueError("Unexpected unguarded truncate")
    require(snapshot is None, "saved length never installed")
    return src, False, tuple(actions)


def write_list(edits):
    return "[" + ", ".join("." + e for e in edits) + "]"


def expand(actions, callback):
    choices = []
    for action in actions:
        if action == "resume":
            choices.append(
                [".write " + write_list(edits) for edits in callback.branches]
            )
        elif action == "bind":
            choices.append([".write [.append]"])
        else:
            choices.append([".push ." + action])
    return product(*choices)


def rule_literals(row, callback):
    src, transfer, actions = row
    source = "none" if src is None else "some ." + src
    for edits in expand(actions, callback):
        yield f"⟨{source}, {str(transfer).lower()}, [{', '.join(edits)}]⟩"


def lean_scopes(s, profiles, callback):
    check_context(s)
    rows = {region(src, path) for src, paths in profiles.items() for path in paths}
    encoded = ["  " + text for row in rows for text in rule_literals(row, callback)]
    callback_paths = ", ".join(write_list(edits) for edits in callback.branches)
    return (
        """
namespace Omega.DriverScope.Compiled
def callbackWrites : List (List Write) := ["""
        + callback_paths
        + """]
def maximumCallbackWrites : Nat := """
        + str(max(map(len, callback.branches)))
        + """
private theorem callbackValid : callbackWrites.all
    (fun writes => writes.all (· == .append) && decide (writes.length ≤ maximumCallbackWrites)) = true := by decide

theorem callback_growth {initial final : List α} (route : edits ∈ callbackWrites)
    (run : Writes edits initial final) :
    ∃ suffix, final = initial ++ suffix ∧ suffix.length ≤ maximumCallbackWrites := by
  have valid := Bool.and_eq_true_iff.mp (List.all_eq_true.mp callbackValid edits route)
  obtain ⟨s, result, size⟩ := writes_extend run valid.1
  exact ⟨s, result, size ▸ of_decide_eq_true valid.2⟩
#print axioms callback_growth

def program : List Rule := [
"""
        + ",\n".join(sorted(set(encoded)))
        + """
]
private theorem all_valid : program.all Rule.valid = true := by decide
theorem returned_bindings {initial final : List α} (run : Run program (initial,[]) (final,[])) :
    final = initial := restored (fun r h => (List.all_eq_true.mp all_valid) r h) run
#print axioms returned_bindings
end Omega.DriverScope.Compiled
"""
    )
