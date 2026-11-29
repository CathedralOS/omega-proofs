"""Recover every binding-vector write in the MIR of the comparison continuation."""

import re
from dataclasses import dataclass

from soundness.driver_flow.envelope import require
from soundness.driver_flow.mir import Graph, only

FUNCTIONS = {
    "resume": r"comparison::<impl [^\n]+>::resume",
    "enter_heads": "enter_heads",
    "inferred_sort": "inferred_sort",
    "head": "head",
    "signature": r"typing::<impl [^\n]+>::signature",
}


def bodies(mir):
    return {
        name: only(
            re.findall(
                rf"^fn ({pattern}\([^\n]*?\) -> [^\n]+? \{{\n.*?^\}})$",
                mir,
                re.M | re.S,
            ),
            name,
        )
        for name, pattern in FUNCTIONS.items()
    }


@dataclass
class Callback:
    branches: tuple
    counts: dict
    bodies: dict


def uses(graph, local):
    name = re.compile(rf"\b{local}\b")
    return [
        (pc, line)
        for pc in sorted(graph.normal)
        for line in graph.blocks[pc]
        if not line.startswith("Storage") and name.search(line)
    ]


def consumer(graph, binding, local):
    return only(
        ((pc, line) for pc, line in uses(graph, local) if line != binding),
        "consumer of " + local,
    )


def signature_projection(g):
    ctx = g.binding("self")
    _, line = only(uses(g, ctx), "read of Context by signature()")
    alias = re.fullmatch(rf"(_\d+) = &\(\(\*{ctx}\)\.2: signature::Signature\);", line)
    require(alias is not None, "signature() exposed a different context field")
    _, result = consumer(g, line, alias[1])
    require(result == f"_0 = &(*{alias[1]});", "signature() returned another borrow")


def effects(name, g):
    ctx = g.binding("context")
    edits = {}
    for _, line in uses(g, ctx):
        m = re.fullmatch(r"(_\d+) = (.*);", line)
        require(m is not None, f"{name} wrote through or moved its context: {line}")
        alias, rhs = m.groups()
        pc, call = consumer(g, line, alias)
        if rhs == f"&(*{ctx})":
            shared = (
                "typing::Context::signature"
                if name in {"head", "inferred_sort"}
                else "(?:head|inferred_sort)"
            )
            args = (
                f"move {alias}"
                if name in {"head", "inferred_sort"}
                else rf"move _\d+, move {alias}(?:, move _\d+)+"
            )
            require(
                re.fullmatch(rf"_\d+ = {shared}\({args}\) -> \[.*\];", call),
                "unreviewed shared context consumer: " + call,
            )
        elif rhs == f"&mut (*{ctx})":
            require(
                name == "resume"
                and re.fullmatch(
                    rf"_\d+ = enter_heads\(move _\d+, move {alias}, move _\d+, move _\d+\) -> \[.*\];",
                    call,
                ),
                "unreviewed mutable context consumer: " + call,
            )
            edits[pc] = "enter_heads"
        elif rhs == f"&mut ((*{ctx}).0: std::vec::Vec<arena::Handle<term::Term>>)":
            require(name in {"resume", "enter_heads"}, "shared helper wrote a binding")
            mut = re.fullmatch(
                rf"_\d+ = Vec::<Handle<Term>>::(push|truncate)\(move {alias}, (move _\d+|const 0_usize)\) -> \[.*\];",
                call,
            )
            require(
                mut and (mut[1] == "push" or mut[2] == "const 0_usize"),
                "unreviewed write to comparison bindings: " + call,
            )
            edits[pc] = "append" if mut[1] == "push" else "clear"
        else:
            raise ValueError(
                f"{name} has an unclassified access to the caller's context: {line}"
            )
    return edits


def paths(g, edits, nested):
    # Count effects on every normal return, including error results. Ignore
    # paths ending in abort/unwind; none can return to the driver.
    returning = {pc for pc in g.normal if g.blocks[pc][-1] == "return;"}
    reverse = {pc: [] for pc in g.normal}
    for pc in g.normal:
        for target in g.targets(pc):
            reverse[target].append(pc)
    reaching = set(returning)
    work = list(returning)
    while work:
        for pred in reverse[work.pop()]:
            if pred not in reaching:
                reaching.add(pred)
                work.append(pred)
    # A no-write cycle has a finite set of effects. A returning cycle that
    # writes on every lap needs a loop invariant before traces can be listed.
    for site, edit in edits.items():
        if site not in reaching or (edit == "enter_heads" and not any(nested)):
            continue
        visited = set()
        successors = list(g.targets(site))
        while successors:
            node = successors.pop()
            require(
                node != site, "returning comparison cycle can write the binding vector"
            )
            if node not in visited and node in reaching:
                visited.add(node)
                successors.extend(g.targets(node))
    work = [(0, ())]
    seen = set()
    ends = set()
    while work:
        pc, prefix = work.pop()
        if (pc, prefix) in seen or pc not in reaching:
            continue
        seen.add((pc, prefix))
        edit = edits.get(pc)
        branches = nested if edit == "enter_heads" else ((edit,),) if edit else ((),)
        for branch in branches:
            trace = prefix + branch
            if pc in returning:
                ends.add(trace)
            work.extend((target, trace) for target in g.targets(pc))
    require(ends, "comparison has no normal return")
    return tuple(sorted(ends))


def summarize(compiled):
    graphs = {name: Graph(body) for name, body in compiled.items()}
    signature_projection(graphs["signature"])
    sites = {n: effects(n, g) for n, g in graphs.items() if n != "signature"}
    heads = paths(graphs["enter_heads"], sites["enter_heads"], ())
    resume = paths(graphs["resume"], sites["resume"], heads)
    return Callback(
        resume,
        {
            n: {"blocks": len(g.blocks), "writes_or_delegations": len(sites.get(n, {}))}
            for n, g in graphs.items()
        },
        compiled,
    )


def callback_summary(mir):
    return summarize(bodies(mir))
