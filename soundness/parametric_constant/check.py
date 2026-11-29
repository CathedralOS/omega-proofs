"""Relate the checked physical universe substitution to scoped constant typing in Lean."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess

from soundness.ground.product_frames import exact
from soundness.parametric_constant.observation import observation_source
from soundness.receiver.example import run_example
from soundness.reduction.check_focus import KERNEL, term_layout
from soundness.typing import polymorphic

HERE = Path(__file__).resolve().parent


def equation(source, first, following, expected, fields=None):
    """Consume the entire Verus definition, translating only reviewed alternatives."""
    text = source[source.index(first):source.index(following, source.index(first))]
    compact = lambda value: "".join(value.split())
    pattern = re.escape(compact(expected))
    for field, choices in (fields or {}).items():
        pattern = pattern.replace(re.escape("@" + field + "@"), "(?P<" + field + ">" +
                                  "|".join(re.escape(compact(c)) for c in choices) + ")")
    match = re.fullmatch(pattern, compact(text))
    if not match:
        raise ValueError(f"Review the equation for {first}: {text}")
    return match.groupdict()


def physical_inputs(compiler):
    src = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    levels = polymorphic.argument_code(src)
    trees = polymorphic.tree_code((compiler / KERNEL / "substitution.rs").read_text(encoding="utf8"))
    leaf = (HERE.parent / "typing" / "physical_leaf.rs.in").read_text(encoding="utf8")
    return levels, trees, leaf


def translate(compiler, levels, trees, leaf):
    replacement = equation(levels, "pub(super) open spec fn replacement", "spec fn arguments_at", """
        pub(super) open spec fn replacement(l:&Level,args:Seq<Level>)->Level decreases l {
          match l {
            Level::Constant(n)=>Level::Constant(*n),
            Level::Parameter(i)=>if *i<args.len() {args[@PARAM@ as int]} else {*l},
            Level::Successor(x)=>Level::Successor(Box::new(replacement(x,args))),
            Level::Maximum(a,b)=>Level::Maximum(Box::new(replacement(@LEFT@,args)),Box::new(replacement(@RIGHT@,args))),
          }
        }""", {"PARAM": ["*i", "0"], "LEFT": ["a", "b"], "RIGHT": ["a", "b"]})
    mapped = "ls.map_values(|v:Level|cloned_universes::replacement(&v,args))"
    labels = equation(trees, "pub(super) open spec fn label_instance", "pub(super) open spec fn instance", """
        pub(super) open spec fn label_instance(l:Label,args:Seq<Level>)->Label {
          match l {
            Label::Universe(Sort::Type(v))=>Label::Universe(Sort::@RELEVANT@(cloned_universes::replacement(&v,args))),
            Label::Universe(Sort::Strict(v))=>Label::Universe(Sort::@STRICT@(cloned_universes::replacement(&v,args))),
            Label::Global(i,ls)=>Label::Global(i,@GLOBAL@),
            _=>l,
          }
        }""", {"RELEVANT": ["Type", "Strict"], "STRICT": ["Type", "Strict"], "GLOBAL": [mapped, "ls"]})
    equation(trees, "pub(super) open spec fn instance", "proof fn closed_label", """
        pub(super) open spec fn instance(t:Tree,args:Seq<Level>)->Tree decreases t {
          Tree::Node{label:label_instance(t->Node_label,args),binders:t->Node_binders,
            children:Seq::new(t->Node_children.len(),|i:int|if 0<=i<t->Node_children.len()
                {instance(t->Node_children[i],args)} else {arbitrary()})}
        }""")

    # The final theorem receives precisely the bounds and the same selected root as the physical proof.
    start = leaf.index("pub(super) proof fn represented_constant_write")
    contract = leaf[leaf.index("    ensures ", start):leaf.index("\n{", start)]
    bounds = equation(contract + "@END@", "ensures", "@END@", """
        ensures witness(before,query).0==(Tree::Node{label:Label::Global(id,args),binders:Seq::empty(),children:Seq::empty()}),
            id<sig.len(),args.len()==sig[id as int].level_arity,physical_universes::arguments_scoped(args,@BOUND@),
            witness(after,result).0==physical_universes::instance(witness(before,physical(sig[id as int].ty)).0,args)
    """, {"BOUND": ["caller", "sig[id as int].level_arity"]})

    source = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    _, kinds = term_layout(compiler)
    layout = re.search(r"\nterm_layout! \{(.*?)\n\}", source, re.S)[1]
    binders = [re.findall(r": (\d+)", line) for line in layout.strip().splitlines()]
    names = [k[0].lower() + k[1:] for k in kinds]
    values = {
        **replacement, "PARAM": "i" if replacement["PARAM"] == "*i" else "0",
        **{k: ("relevant" if labels[k] == "Type" else "strict") for k in ("RELEVANT", "STRICT")},
        "GLOBAL": "(ls.map (replace args))" if labels["GLOBAL"] == mapped else "ls",
        "BOUND": "caller" if bounds["BOUND"] == "caller" else "decls[id].arity",
        "SHAPES": "\n".join(f"  | {name}" for name in names),
        "BINDERS": "\n".join(f"  | .{k} => [{', '.join(bs)}]" for k, bs in zip(names, binders, strict=True)),
        "LABELS": "\n".join(f"  | .{k} => .compound {n}" for n, k in enumerate(names)),
    }
    physical = (HERE / "Physical.lean.in").read_text(encoding="utf8")
    for field, value in values.items():
        physical = physical.replace(f"@@{field}@@", value)
    if "@@" in physical:
        raise ValueError("Unfilled physical equation")
    return physical


def audit_interface():
    typing = HERE.parent / "typing"
    scope = (HERE.parent / "binders" / "level_scope.rs.in").read_text(encoding="utf8")
    exact(scope, """match l { Level::Constant(_) => true, Level::Parameter(i) => *i < arity,
                     Level::Successor(inner) => scoped(inner, arity),
                     Level::Maximum(a, b) => scoped(a, arity) && scoped(b, arity), }""")
    scoped = (typing / "level_scope_result.rs.in").read_text(encoding="utf8")
    exact(scoped, "forall|i:int|0<=i<args.len() ==> scoped(&#[trigger] args[i],bound)")
    leaf = (typing / "physical_leaf.rs.in").read_text(encoding="utf8")
    exact(leaf, """synthesis(&old(arena).terms,bindings@,sig@,witness(&old(arena).terms,term).0,arity)
          ==Some(witness(&final(arena).terms,h).0)""")


def check(lean, compiler, out):
    audit_interface()
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(out))
    def run(module, failure=None):
        cmd = [lean, "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"]
        job = subprocess.run(cmd, cwd=out, env=env, capture_output=True, text=True, encoding="utf8")
        report = job.stdout + job.stderr
        (out / (module + ".log")).write_text(report, encoding="utf8")
        if failure:
            if not job.returncode or failure not in report:
                raise RuntimeError(f"{module} missed {failure}: {report}")
        elif job.returncode:
            raise RuntimeError(report)
        return report

    shutil.copyfile(HERE.parent / "dependent" / "Dependent.lean", out / "Dependent.lean")
    run("Dependent")
    levels, trees, leaf = physical_inputs(compiler)
    source = translate(compiler, levels, trees, leaf)
    (out / "Physical.lean").write_text(source, encoding="utf8")
    run("Physical")
    rule = (HERE / "ConstantRule.lean").read_text(encoding="utf8")
    (out / "ConstantRule.lean").write_text(rule, encoding="utf8")
    report = run("ConstantRule")
    expected = {"level_substitution": "propext", "term_substitution": "propext, Quot.sound",
                "inferred_constant": "propext, Quot.sound"}
    for theorem, axioms in expected.items():
        message = f"'Omega.ParametricConstant.{theorem}' depends on axioms: [{axioms}]"
        if message not in report.splitlines():
            raise ValueError(f"Unexpected axioms for {theorem}: {report}")
    observations = run_example(compiler, out, "polymorphic_constant_type")
    (out / "public-observations.txt").write_text(observations, encoding="utf8")
    fixture = observation_source((HERE / "Observation.lean.in").read_text(encoding="utf8"), observations)
    (out / "Observation.lean").write_text(fixture, encoding="utf8")
    run("Observation")

    # Mutate equations before translation so Lean sees the incorrect Verus operation.
    lookup, proof = leaf.split("pub(super) proof fn represented_constant_write", 1)
    wrong_scope = lookup + "pub(super) proof fn represented_constant_write" + proof.replace(
        "arguments_scoped(args,caller)", "arguments_scoped(args,sig[id as int].level_arity)", 1)
    controls = [
        ("FirstArgument", levels.replace("args[*i as int]", "args[0 as int]", 1), trees, leaf, "level_substitution"),
        ("StaleNested", levels, trees.replace("ls.map_values(|v:Level|cloned_universes::replacement(&v,args))",
                                              "ls", 1), leaf, "term_substitution"),
        ("DeclarationScope", levels, trees, wrong_scope, "inferred_constant"),
    ]
    for name, ls, ts, result, theorem in controls:
        bad = translate(compiler, ls, ts, result)
        if bad == source:
            raise ValueError(f"Missing control {name}")
        module = name + "Physical"
        (out / (module + ".lean")).write_text(bad, encoding="utf8")
        run(module)
        mutated = rule.replace("import Physical", "import " + module)
        (out / (name + ".lean")).write_text(mutated, encoding="utf8")
        log = run(name, "error:")
        first = mutated[:mutated.index("theorem " + theorem)].count("\n") + 1
        end = mutated.index("\n\n", mutated.index("theorem " + theorem))
        last = mutated[:end].count("\n") + 1
        if not any(first <= int(n) <= last for n in re.findall(r"\.lean:(\d+):\d+: error:", log)):
            raise ValueError(f"{name} missed {theorem}: {log}")
    print("Scoped constant typing, public Rust readback and three discriminating mutations passed.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    check(args.lean, args.compiler, args.out)
