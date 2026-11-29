"""Identify physical binding saves, mutations and restores in compiled loop paths."""

import re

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
                    and "::resume(" in calls[0],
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
            actions.append("change")
        else:
            raise ValueError("Unexpected unguarded truncate")
    require(snapshot is None, "saved length never installed")
    return src, False, tuple(actions)


def lean_scopes(s, profiles):
    check_context(s)
    rows = {region(src, path) for src, paths in profiles.items() for path in paths}
    encoded = []
    for src, transfer, actions in sorted(rows, key=str):
        mode_expr = "none" if src is None else "some ." + src
        word = ", ".join(".change" if a == "change" else ".push ." + a for a in actions)
        encoded.append(f"  ⟨{mode_expr}, {str(transfer).lower()}, [{word}]⟩")
    return (
        """
namespace Omega.DriverScope.Compiled
def program : List Rule := [
"""
        + ",\n".join(encoded)
        + """
]
private theorem all_valid : program.all Rule.valid = true := by decide
theorem returned_bindings {initial final : List α} (run : Run program (initial,[]) (final,[])) :
    final = initial := restored (fun r h => (List.all_eq_true.mp all_valid) r h) run
#print axioms returned_bindings
end Omega.DriverScope.Compiled
"""
    )
