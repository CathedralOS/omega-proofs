"""Translate the finite raw-tree remapper's supported equations to Lean."""

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent


def map_source(source):
    definition = source.split("spec fn map_raw(", 1)[1].split("\n}", 1)[0] + "}"
    compact = "".join(definition.split())
    atom, sep, constructors = compact.partition("Raw::Pi(a,b)=>")
    match = re.fullmatch(
        r"t:Raw,op:Action,d:nat\)->Rawdecreases\(ifopisReplace\{1nat\}else\{0nat\}\),t,"
        r"\{ifop==Action::Lift\(0\)\{t\}else\{matcht\{Raw::Variable\(i\)=>matchop\{"
        r"Action::Lift\(k\)=>ifi(<|<=)d\{t\}else\{Raw::Variable\(\(i\+(k|0)\)asu32\)\},"
        r"Action::Replace\(x\)=>ifi==d\{map_raw\(x,Action::Lift\((d|0)\),(0|d)\)\}"
        r"elseifi>d\{Raw::Variable\(\(i-(\d+)\)asu32\)\}else\{t\},\},",
        atom,
    )
    if not sep or not match:
        raise ValueError("Unexpected variable or identity equation in map_raw")
    comparison, amount, crossed, cutoff, decrement = match.groups()
    children = "Raw::Pi(a,b)=>" + constructors
    rules = {}
    for tag in ("Pi", "Lambda", "Apply"):
        pattern = (
            r"Raw::"
            + tag
            + r"\(a,b\)=>Raw::"
            + tag
            + r"\(Box::new\(map_raw\(\*a,op,(d(?:\+1)?)\)\),"
            r"Box::new\(map_raw\(\*b,op,(d(?:\+1)?)\)\)\),"
        )
        step = re.match(pattern, children)
        if not step:
            raise ValueError("Unexpected child order or binder count for " + tag)
        rules[tag] = [f"({d})" if d != "d" else d for d in step.groups()]
        children = children[step.end() :]
    if children != "_=>t,}}}":
        raise ValueError("Unexpected constant or universe equation")
    # The Verus theorem proves fits for every successful physical result,
    # making the two u32 casts agree with unbounded Lean index arithmetic.
    text = f"""import RuntimeTree
namespace Omega.Strengthening.Runtime
def shiftedIndex (d k i : Nat) := if i {comparison} d then i else i+{amount}
"""
    for op, extra, ty, var in (
        ("shift", "k", "Nat", "shiftedIndex d k i"),
        ("replace", "a", "Tree", "replaceVar d a i"),
    ):
        if op == "replace":
            text += (
                f"def replaceVar (d : Nat) (a : Tree) (i : Nat) : Tree :=\n"
                f"  if i = d then shift {cutoff} {crossed} a else if d < i then .var (i-{decrement}) else .var i\n"
            )
        leaf = ".var (" + var + ")" if op == "shift" else var
        text += (
            f"def {op} (d : Nat) ({extra} : {ty}) : Tree → Tree\n"
            f"  | .var i => {leaf}\n  | .const i => .const i\n  | .univ l => .univ l\n"
        )
        for rust, lean in (("Pi", "pi"), ("Lambda", "lam"), ("Apply", "app")):
            l, r = rules[rust]
            text += f"  | .{lean} x y => .{lean} ({op} {l} {extra} x) ({op} {r} {extra} y)\n"
    return text + "end Omega.Strengthening.Runtime\n"


def check(run):
    source = (HERE / "application_substitution.rs.in").read_text(encoding="utf8")
    status, log = run("ApplicationMap", map_source(source))
    if status or "sorryAx" in log:
        raise RuntimeError(log)


def reject_capture(run, theorem):
    source = (HERE / "application_substitution.rs.in").read_text(encoding="utf8")
    pi = "Raw::Pi(a,b) => Raw::Pi(Box::new(map_raw(*a,op,d)),Box::new(map_raw(*b,op,d+1)))"
    if source.count(pi) != 1:
        raise ValueError("Expected one Pi equation in the physical tree map")
    capture = map_source(source.replace(pi, pi.replace("d+1", "d"))).removeprefix(
        "import RuntimeTree\n"
    )
    first = "namespace Omega.Strengthening.Runtime\n"
    program = theorem.replace("import ApplicationMap\n", "").replace(
        first, capture + "\n" + first, 1
    )
    status, log = run("CaptureArgumentInFiber", program)
    lines = program.splitlines()
    start = next(
        i for i, line in enumerate(lines, 1) if line.startswith("theorem erase_shift ")
    )
    end = next(
        i
        for i, line in enumerate(lines, 1)
        if line.startswith("private theorem shift_add ")
    )
    if not status or not any(f".lean:{i}:" in log for i in range(start, end)):
        raise RuntimeError(
            "Expected capture under the Pi binder to invalidate renaming: " + log
        )
