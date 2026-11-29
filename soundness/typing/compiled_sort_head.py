"""Follow the successful rustc normalization route for an already literal sort."""

import re

from soundness.driver_flow.envelope import require
from soundness.driver_flow.mir import Graph
from soundness.typing.compiled_leaf import function


def sort_head(mir, sort_tag):
    names = (
        "inferred_sort",
        "weak_head_normalize",
        "weak_head_normalize_retaining",
        "weak_head_focus",
    )
    graphs = {name: Graph(function(mir, name)) for name in names}
    arena, context, subject, inferred, budget = (
        "arena",
        "context",
        "subject",
        "inferred",
        "budget",
    )
    sort = ("sort", "the supplied sort")

    def evaluate(name, args):
        graph = graphs[name]
        values = {f"_{n}": value for n, value in enumerate(args, 1)}

        def read(expr):
            expr = re.sub(r"^(?:move |copy |&(?:mut )?)+", "", expr)
            if expr.startswith("(*") and expr.endswith(")"):
                return read(expr[2:-1])
            if expr in values:
                return values[expr]
            if expr.startswith("const "):
                return expr
            if m := re.fullmatch(r"\(\((_\d+) as (Continue|Sort)\)\.0: .*\)", expr):
                tag, field = read(m[1])
                require(tag == m[2].lower(), "read from another MIR variant")
                return field
            if m := re.fullmatch(r"discriminant\((.+)\)", expr):
                return {"sort": sort_tag, "none": 0, "continue": 0}[read(m[1])[0]]
            if expr == "Option::<(Handle<Term>, usize)>::None":
                return ("none",)
            called = re.fullmatch(r"(.+)\(([^()]*)\)", expr)
            require(called is not None, f"unexpected sort normalization operand {expr}")
            callee = called[1]
            actual = [read(x) for x in called[2].split(", ")] if called[2] else []
            if callee == "typing::Context::signature" and actual == [context]:
                return "signature"
            if callee.startswith("weak_head_normalize_retaining::<"):
                return evaluate("weak_head_normalize_retaining", actual)
            if callee in graphs:
                return evaluate(callee, actual)
            if callee in {
                "term::TermArena::get",
                "term::TermArena::node",
            } and actual == [arena, inferred]:
                return sort
            if callee == "Vec::<(Handle<Term>, usize)>::new" and not actual:
                return ("empty frames",)
            if callee == "Vec::<(Handle<Term>, usize)>::pop" and actual == [
                ("empty frames",)
            ]:
                return ("none",)
            if callee in {
                "Result::<Handle<Term>, CoreError>::Ok",
                "Result::<Sort, CoreError>::Ok",
            }:
                return ("ok", *actual)
            if (
                callee == "<Result<Handle<Term>, CoreError> as Try>::branch"
                and actual[0][0] == "ok"
            ):
                return ("continue", actual[0][1])
            raise ValueError(
                f"unexpected operation on the literal-sort path: {expr}, {actual}"
            )

        pc = 0
        visited = set()
        while pc not in visited:
            visited.add(pc)
            next_pc = None
            for line in graph.blocks[pc]:
                if line.startswith("Storage"):
                    continue
                if line == "return;":
                    return values["_0"]
                if line.startswith("goto -> "):
                    next_pc = graph.edges[pc]["goto"]
                elif m := re.fullmatch(r"switchInt\((.*?)\) -> .*;", line):
                    tag = read(m[1])
                    next_pc = graph.edges[pc].get(
                        str(tag), graph.edges[pc]["otherwise"]
                    )
                elif m := re.fullmatch(r"drop\((_\d+)\) -> \[.*\];", line):
                    require(
                        read(m[1]) in (sort, ("empty frames",)),
                        "unexpected dropped value",
                    )
                    next_pc = graph.edges[pc]["return"]
                else:
                    assignment = re.fullmatch(r"(_\d+) = (.*?)( -> \[.*\])?;", line)
                    require(
                        assignment is not None,
                        f"unexpected literal-sort instruction {line}",
                    )
                    values[assignment[1]] = read(assignment[2])
                    if assignment[3]:
                        next_pc = graph.edges[pc]["return"]
            require(next_pc is not None, "unterminated sort read")
            pc = next_pc
        raise ValueError(f"unexpected loop normalizing a literal sort in {name}")

    require(
        evaluate("inferred_sort", [arena, context, subject, inferred, budget])
        == ("ok", sort[1]),
        "inferred_sort did not return the sort at the child result handle",
    )
    return {name: len(graph.blocks) for name, graph in graphs.items()}
