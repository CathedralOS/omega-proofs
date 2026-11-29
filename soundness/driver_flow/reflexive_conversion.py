"""Check the early result of the compiled Convert arm before the pending frame is popped."""

import re
from pathlib import Path

from soundness.driver_flow.envelope import require
from soundness.driver_flow.mir import Graph, driver_body, only
from soundness.driver_flow.root_check import query_fields
from soundness.driver_flow.schedule import variants
from soundness.ground.declarations import KERNEL
from soundness.strengthening.grant_consistency_check import check_module

RUNTIME = Path(__file__).resolve().parents[1] / "inference_cache"
NAMESPACE = "Omega.Strengthening.Runtime.ReflexiveConversion."
HANDLE_IMPL = Path("source-rust/foundation/arena/src/arena.rs")
SLOW = """
    pending.push(Pending::ConversionScope { prefix: context.bindings.len(), });
    pending.push(Pending::Conversion(comparison::Work::SharedSort(query)));
    current = Operation::Infer(query.shared_type);
    continue;
"""


def tokens(source):
    return re.findall(r"\w+|[^\w\s]", source)


def arm_source(typing):
    start = only(re.finditer(r"(?m)^( +)Operation::Convert\(query\) => \{\n", typing), "Convert arm")
    end = typing.index("\n" + start[1] + "}\n", start.end())
    body = tokens(typing[start.end():end])
    if body == tokens(SLOW):
        return "infer"
    require(body == tokens("if query.terms.left == query.terms.right { JudgmentValue::Converted(true) } else {"
                           + SLOW + "}"), "unrecognized Convert arm")
    return "reflexive"


def handle_equality(source):
    body = only(re.finditer(r"impl<T> PartialEq for Handle<T> \{(.*?)^\}", source, re.S | re.M), "handle equality")
    eq = only(re.finditer(r"fn eq\(&self, other: &Self\) -> bool \{([^{}]*)\}", body[1]), "equality return")
    fields = re.fullmatch(r"self\.(\w+) == other\.\1 && self\.(\w+) == other\.\2", " ".join(eq[1].split()))
    require(fields and set(fields.groups()) == {"arena_index", "generation"}, "handle equality lost slot or generation")
    return tuple("slot" if f == "arena_index" else "generation" for f in fields.groups())


def instructions(g, pc):
    return [line for line in g.blocks[pc] if not re.fullmatch(r"Storage(?:Dead|Live)\(_\d+\);", line)]


def project(body, typing):
    g = Graph(body)
    current, pending = g.binding("current"), g.binding("pending")
    op_switch = only((pc for pc in g.normal if len(g.edges[pc]) >= 7
                      and any(f"discriminant({current})" in line for line in g.blocks[pc])), "operation switch")
    tag = variants(typing, "Operation").index("Convert")
    entry = g.edges[op_switch][str(tag)]
    assign, left, right, test = instructions(g, entry)
    query = re.fullmatch(rf"(_\d+) = copy \(\({current} as Convert\)\.0: typing::judgments::comparison::Query<'_>\);", assign)
    require(query, "compared a different pending query")
    def operand(line):
        field = re.fullmatch(rf"(_\d+) = &\(\({query[1]}\.0: typing::judgments::comparison::Terms\)\."
                             r"([01]): arena::Handle<term::Term>\);", line)
        require(field, "comparison operand does not belong to the query")
        return field[1], ("left", "right")[int(field[2])]
    lhs, first = operand(left)
    rhs, second = operand(right)
    require(first != second, "compared one operand with itself")
    guard = re.fullmatch(rf"(_\d+) = <Handle<Term> as PartialEq>::eq\(move {lhs}, move {rhs}\) -> .*;", test)
    require(guard, "missing full handle equality call")
    switch = g.edges[entry]["return"]
    require(instructions(g, switch) == [f"switchInt(move {guard[1]}) -> [0: bb{g.edges[switch]['0']}, "
                                        f"otherwise: bb{g.edges[switch]['otherwise']}];"], "guard did not select the result")
    yes = g.edges[switch]["otherwise"]
    pop = g.find(">>::pop(")
    value = re.search(r"(?m)^\s*debug value => (_\d+);", g.header)[1]
    returned, dest = instructions(g, yes)
    result = re.fullmatch(rf"{value} = JudgmentValue::Converted\(const (true|false)\);", returned)
    require(result and dest == f"goto -> bb{pop};", "early return changed state, frame or destination")
    receiver, call = instructions(g, pop)
    require(re.fullmatch(rf"(_\d+) = &mut {pending};", receiver)
            and re.fullmatch(rf"_\d+ = Vec::<judgments::Pending<'_>>::pop\(move {receiver.split()[0]}\) -> .*;", call),
            "result was not delivered to the pending caller")
    return first, second, result[1]


def reject(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise ValueError("changed conversion was accepted by the gate")


def render(fields, projection):
    left, right, answer = projection
    guard = " && ".join(f"q.{left}.{f} == q.{right}.{f}" for f in fields)
    return f"""import ReflexiveConversion
namespace Omega.Strengthening.Runtime.ReflexiveConversion
open Omega.DriverFlow Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck
def sourceEntry (q : Query Key) (s : S) : Option (Bool × S) :=
  if {guard} then some ({answer},s) else none

theorem source_agrees (q : Query Key) (s : S) : sourceEntry q s = immediate q s := by
  obtain ⟨⟨l,lg⟩,⟨r,rg⟩,ty⟩ := q
  simp [sourceEntry,immediate,Key.mk.injEq]

theorem source_dispatch {{q : Query Key}} {{s last : S}}
    (hit : sourceEntry q s = some (answer,last)) (wiring : Wiring)
    (stack : List (Slot C Key)) (table : Table Key) :
    last = s ∧ Handles.Step wiring [rule]
      ⟨.run "Convert" .converted,stack,table⟩ ⟨.converted answer,stack,table⟩ [] := by
  rw [source_agrees] at hit
  exact dispatch hit (by simp) wiring stack table

#print axioms source_agrees
#print axioms source_dispatch
end Omega.Strengthening.Runtime.ReflexiveConversion
"""


def check(run, compiler, mir):
    common = ("propext",)
    check_module(run, "ReflexiveConversion", {
        **{NAMESPACE + name: common for name in ("immediate_iff", "dispatch", "Example.missing_declaration")},
        **{NAMESPACE + name: ("propext", "Quot.sound") for name in ("typed", "checks")},
        NAMESPACE + "Example.different_generation": (),
    }, RUNTIME)
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    if arm_source(typing) == "infer":
        return "carrier first"
    fields = handle_equality((compiler / HANDLE_IMPL).read_text(encoding="utf8"))
    require(query_fields(mir)[0] == ["actual", "expected", "carrier"], "ordinary query fields changed")
    body = driver_body(mir)
    routes = project(body, typing)
    source = render(fields, routes)
    status, report = run("ReflexiveConversionSource", source)
    require(not status and "sorryAx" not in report, report)
    for name in ("source_agrees", "source_dispatch"):
        expected = f"'{NAMESPACE}{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        require(expected in " ".join(report.split()), report)
    guard = "query.terms.left == query.terms.right"
    reject(arm_source, typing.replace(guard, "query.terms.left == query.shared_type"))
    reject(arm_source, typing.replace(guard + " {", guard + " { pending.clear();"))
    handle_source = (compiler / HANDLE_IMPL).read_text(encoding="utf8")
    reject(handle_equality, handle_source.replace(" && self.generation == other.generation", ""))
    bad = body.replace("JudgmentValue::Converted(const true);", "JudgmentValue::Converted(const false);")
    status, report = run("ReflexiveConversionWrongVerdict", render(fields, project(bad, typing)))
    require(status and "unsolved goals" in report and "sorryAx" in report,
            "wrong compiled verdict did not fail the agreement theorem: " + report)
    return "same handle"
