"""Read the Rust head-reduction match and check its branches against Rules.lean."""
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
SOURCE = Path("source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/conversion.rs")

# The entries name the corresponding Lean constructor and every Rust field
# in its Lean order. A Rust pattern can select any of these fields.
FRAMES = {
    "Apply": ("apply", "function argument"), "Fst": ("fst", "pair"),
    "Snd": ("snd", "pair"), "CaseTwo": ("caseTwo", "motive zero_branch one_branch scrutinee"),
    "IdElim": ("idElim", "motive base endpoint proof"),
    "SquashElim": ("squashElim", "proposition function scrutinee"),
    "BoxElim": ("boxElim", "motive body scrutinee"),
}
HEADS = {
    "Lambda": ("lambda", "domain body"), "Pair": ("pair", "first second"),
    "TwoZero": ("twoZero", ""), "TwoOne": ("twoOne", ""),
    "Refl": ("refl", "ty value"), "SquashIntro": ("squashIntro", "ty value"),
    "BoxIntro": ("boxIntro", "ty value"),
}


def pattern(source, constructors):
    item = re.fullmatch(r"Term::(\w+)(?:\s*\{([^{}]*)\})?", source.strip())
    if not item or item[1] not in constructors:
        raise ValueError(f"Unsupported Rust pattern {source!r}")
    name, fields = constructors[item[1]]
    available = fields.split()
    parts = [s.strip() for s in (item[2] or "").split(",") if s.strip()]
    binds = [s for s in parts if s != ".."]
    if (len(parts) != len(set(parts)) or not set(binds) <= set(available)
            or (".." not in parts and set(binds) != set(available))):
        raise ValueError(f"Unsupported Rust field binding {source!r}")
    return " ".join(["." + name] + [f"v_{s}" if s in binds else "_" for s in available]), binds


def action(expr, bindings):
    def field(name):
        if name not in bindings:
            raise ValueError(f"Unbound Rust field {name!r}")
        return "v_" + name

    if expr in bindings:
        return ".select " + field(expr)
    sub = re.fullmatch(r"substitute\(arena, (\w+), (\w+)\)", expr)
    if sub:
        return f".substitute {field(sub[1])} {field(sub[2])}"
    app = re.fullmatch(r"arena\.insert\(row!\(Apply => (\w+) => (\w+)\)\)", expr)
    if app:
        return f".apply {field(app[1])} {field(app[2])}"
    raise ValueError(f"Unsupported reduction action {expr!r}")


def translate(source):
    text = " ".join(source.split())
    start = ("while let Some((parent, slot)) = frames.pop() { "
             "match (arena.get(parent), arena.get(current)) { ")
    stop = "_ => {} } current = replace_head_focus(arena, parent, slot, current);"
    if text.count(start) != 1 or text.count(stop) != 1:
        raise ValueError("Cannot identify the shipped head-reduction match")
    remaining = text.split(start)[1].split(stop)[0].strip()
    term = r"Term::\w+(?:\s*\{[^{}]*\})?"
    arm = re.compile(r"\((" + term + r"), (" + term + r")\) => \{ "
                     r"budget\.consume\(\)\?; current = ([^;]+); continue 'normalize; \}")
    rows = []
    while remaining:
        item = arm.match(remaining)
        if not item:
            raise ValueError(f"Unsupported Rust reduction arm: {remaining[:160]}")
        frame, left = pattern(item[1], FRAMES)
        head, right = pattern(item[2], HEADS)
        if set(left) & set(right):
            raise ValueError("Ambiguous field binding")
        rows.append(f"  | {frame}, {head} => some ({action(item[3], left + right)})")
        remaining = remaining[item.end():].strip()
    return "\n".join(rows + ["  | _, _ => none"])


def generated_theorem(rust):
    return (HERE / "Rules.lean").read_text(encoding="utf-8") + """

namespace Omega.Reduction
def shippedStep : Frame α → Head α → Option (Action α)
""" + translate(rust) + """

theorem shippedStep_exact (frame : Frame α) (head : Head α) :
    shippedStep frame head = specifiedStep frame head := by
  cases frame <;> cases head <;> rfl

#print axioms shippedStep_exact
end Omega.Reduction
"""


def check(lean, compiler, output):
    rust = (compiler / SOURCE).read_text(encoding="utf-8")
    output.mkdir(parents=True, exist_ok=True)
    def prove(source, name):
        path = output / (name + ".lean")
        path.write_text(generated_theorem(source), encoding="utf-8")
        result = subprocess.run([lean, "-DwarningAsError=true", path], capture_output=True,
                                text=True, encoding="utf-8", errors="replace")
        log = result.stdout + result.stderr
        (output / (name + ".log")).write_text(log, encoding="utf-8")
        return result.returncode, log

    code, log = prove(rust, "Shipped")
    if code or "'Omega.Reduction.shippedStep_exact' depends on axioms: [propext]" not in log.splitlines():
        raise RuntimeError(f"Reduction correspondence failed:\n{log}")
    # This remains valid Rust and still spends fuel. It selects the zero
    # branch when the scrutinee is one. Only the independent rules detect it.
    pattern = r"(Term::CaseTwo \{ )one_branch(, \.\. \}, Term::TwoOne\) => \{\s*budget\.consume\(\)\?;\s*current = )one_branch"
    changed, count = re.subn(pattern, r"\g<1>zero_branch\g<2>zero_branch", rust)
    if count != 1:
        raise ValueError("Could not uniquely change the Boolean branch")
    code, log = prove(changed, "WrongBooleanBranch")
    if code == 0 or "rfl" not in log or "twoOne" not in log or "caseTwo" not in log:
        raise RuntimeError(f"Expected the Boolean reduction proof to fail:\n{log}")
