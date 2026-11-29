"""Extract the shared cache prefix and the RememberInference return around a recursive body."""

import re
from itertools import product
from pathlib import Path

from soundness.driver_flow.handle_values import inputs
from soundness.driver_flow.head_program import region
from soundness.driver_flow.leaf_cache import CacheState
from soundness.driver_flow.mir import Graph, driver_body
from soundness.driver_flow.schedule import Schedule
from soundness.driver_flow.signature_mir import require
from soundness.ground.declarations import KERNEL
from soundness.levels.check_rust import replace_once
from soundness.strengthening.grant_consistency_check import check_module

HERE = Path(__file__).parent
ROWS = ("Variable", "Sort", "Constant", "Pi", "Lambda", "Apply")


class SharedTable(CacheState):
    def __init__(self, tags, row, bound, hit):
        super().__init__(tags, row, bound, hit, True)
        self.contents = "initial"

    def call(self, name, args):
        if name.startswith("HashMap::<") and name.endswith(">::clear"):
            require(args == ("table",), "clear used a different map")
            self.contents = "empty"
            self.calls.append("clear")
            return "unit"
        if name.startswith("HashMap::<") and (
            name.endswith(">::insert") or ">::get::<" in name
        ):
            require(args[0] == "table", "map operation used a different table")
            args = (("live-table", self.contents), *args[1:])
        return super().call(name, args)


def refusals(s):
    # Each Rust refusal returns through cleanup. Check every normal successor
    # after the write to the return slot, including the statements in its block.
    graph = s.g
    finished = set()
    visiting = set()

    def cleanup(pc, lines):
        require(
            pc not in visiting and pc not in (s.outer, s.pop, s.op_switch),
            "refused inference reentered the driver",
        )
        for line in lines:
            require(
                line in ("nop;", "return;")
                or line.startswith(
                    ("StorageLive(", "StorageDead(", "drop(", "switchInt(", "goto -> ")
                )
                or re.fullmatch(
                    r"(_[1-9]\d*) = (?:const (?:false|true)|discriminant\(.+\));", line
                ),
                "refused inference continued work: " + line,
            )
        dest = graph.targets(pc)
        if not dest:
            require(lines[-1] == "return;", "refusal did not return")
        visiting.add(pc)
        for nxt in dest:
            if nxt not in finished:
                cleanup(nxt, graph.blocks[nxt])
                finished.add(nxt)
        visiting.remove(pc)

    errors = [pc for pc in graph.normal if graph.result_class(pc) == "error"]
    require(errors, "no compiled driver refusals")
    for pc in errors:
        block = graph.blocks[pc]
        index = next(i for i, line in enumerate(block) if line.startswith("_0 = "))
        cleanup(pc, block[index + 1 :])
    return len(errors)


def source(s):
    refusals(s)
    fields = {}
    tags = {
        v: i
        for enum in ("Operation", "Pending", "Term")
        for i, v in enumerate(s.variants[enum])
        if v in (*ROWS, "Infer", "ReusedInference", "RememberInference")
    }

    def bind(k, v):
        require(
            fields.setdefault(k, v) == v,
            "cache route depends on row, scope or child result",
        )

    def operand(h):
        return {"subject": "subject", "inferred": "child", "cached": "cached"}[h]

    for row, bound, hit in product(
        ROWS, (("None",), ("Some", 0), ("Some", "positive")), (False, True)
    ):
        state = SharedTable(tags, row, bound, hit)
        arm = s.arm(s.term_switch, "Term", row)
        selected = region(s.g, state, 0, {arm: "fresh", s.pop: "pop"})
        # LeafCache.selectedScope comes from the same source and MIR version.
        scope = 0 if bound == ("Some", 0) else "local"
        key = (scope, "subject")
        start = [
            "clone",
            "stack",
            "required",
            *([] if scope == 0 else ["scope"]),
            ("lookup", ("live-table", "initial"), key),
        ]
        if hit:
            require(
                selected == "pop" and not state.stack, "cache hit executed fresh body"
            )
            res = region(s.g, state, s.pop, {s.pop: "pop"})
            require(
                state.calls == [*start, "pop"]
                and res[0] == "Ok"
                and res[1][0] == "judgment",
                "cache hit effects or return changed",
            )
            bind("HIT", operand(res[1][1]))
            continue
        memo = ("RememberInference", *key)
        require(
            selected == "fresh"
            and state.stack == [memo]
            and state.calls == [*start, ("push", memo), "read"],
            "miss failed to suspend the caller at its own row",
        )
        # The fresh body's contract starts at this exact row arm and ends with
        # its inferred judgment and the saved caller frame back on top.
        state.contents = "childTable"
        state.env[s.value] = ("judgment", "inferred")
        before = len(state.calls)
        require(
            region(s.g, state, s.pop, {s.pop: "pop"}) == "pop",
            "remember escaped resumption",
        )
        res = region(s.g, state, s.pop, {s.pop: "pop"})
        require(
            not state.stack
            and res[0] == "Ok"
            and res[1][0] == "judgment"
            and len(state.stored) == 1,
            "miss lost inferred child",
        )
        [(table, (saved, h), out)] = state.stored
        require(
            table[0] == "live-table" and saved == scope,
            "stored in another map or scope",
        )
        prefix = ["pop", "clear"] if state.contents == "empty" else ["pop"]
        require(
            state.calls[before:] == [*prefix, ("store", *state.stored[0]), "pop"],
            "unexpected effects in remember",
        )
        bind("BASE", {"childTable": "childTable", "empty": "(fun _ => none)"}[table[1]])
        bind("STORE_KEY", operand(h))
        bind("STORE_VALUE", operand(out))
        bind("RETURN", operand(res[1][1]))
    program = (HERE / "SharedCacheProgram.lean.in").read_text(encoding="utf8")
    for k, v in fields.items():
        program = program.replace("@" + k + "@", v)
    require("@" not in program, "missing shared cache field")
    return program


def clear_before_insert(body, graph):
    """Insert a clear through a reborrow of the actual insert receiver."""
    pc = graph.find("HashMap::<(InferenceScope, Handle<Term>), Handle<Term>>::insert(")
    call = graph.blocks[pc][-1]
    receiver, _, _ = inputs(call)
    new = max(graph.blocks) + 1
    unit = 1 + max(int(n) for n in re.findall(r"_(\d+)", body))
    edges = call.partition(" -> ")[2]
    clear = call[call.index("HashMap::<") : call.index(">::insert(") + 1] + "::clear"
    clear_edge = re.sub(r"return: bb\d+", f"return: bb{new}", edges)
    insert = (
        f"_{unit} = {clear}(copy {receiver}) -> {clear_edge}\n    }}\n\n    bb{new}: {{\n        "
        + call
    )
    return replace_once(
        replace_once(body, "    bb0: {", f"    let mut _{unit}: ();\n\n    bb0: {{"),
        call,
        insert,
    )


def check(run, compiler, directory, mir):
    kernel = compiler / KERNEL
    typing = (kernel / "typing.rs").read_text(encoding="utf8")
    term = (kernel / "term.rs").read_text(encoding="utf8")

    def schedule(body):
        return Schedule(Graph(body), typing, term)

    body = driver_body(mir)
    s = schedule(body)
    generated = source(s)
    status, log = run("SharedCacheProgram", generated)
    if status or "sorryAx" in log:
        raise RuntimeError(log)
    ns = "Omega.Strengthening.Runtime.SharedCache."
    proof = check_module(
        run,
        "SharedCacheExecution",
        {
            ns + "execution": ("propext", "Quot.sound"),
            ns + "remember": ("propext",),
            ns + "checked": ("propext", "Classical.choice", "Quot.sound"),
        },
        directory,
    )

    wrong = source(schedule(clear_before_insert(body, s.g)))
    require(
        wrong
        == replace_once(
            generated,
            "put childTable (scope,subject)",
            "put (fun _ => none) (scope,subject)",
        ),
        "clear did not change the actual table used for the parent insert",
    )
    altered = replace_once(
        proof,
        "import SharedCacheProgram\nimport LeafCacheExecution",
        "import LeafCacheExecution\n" + wrong.removeprefix("import LeafCacheProgram\n"),
    )
    first = next(
        i
        for i, line in enumerate(altered.splitlines(), 1)
        if line.startswith("theorem execution ")
    )
    last = next(
        i
        for i, line in enumerate(altered.splitlines(), 1)
        if line.startswith("theorem remember ")
    )
    status, log = run("ClearChildCache", altered)
    if not status or not any(f".lean:{i}:" in log for i in range(first, last)):
        raise RuntimeError("Expected erased child entries to break execution:\n" + log)

    from soundness.driver_flow.check import change_block

    pc = next(
        pc
        for pc in sorted(s.g.normal)
        if s.g.result_class(pc) == "error" and s.g.blocks[pc][-1].startswith("goto")
    )
    resumed = change_block(
        body, s, pc, lambda b: re.sub(r"goto -> bb\d+;", f"goto -> bb{s.pop};", b)
    )
    try:
        refusals(schedule(resumed))
    except ValueError as err:
        if "reentered the driver" not in str(err):
            raise
    else:
        raise RuntimeError("A refusal resumed pending cache work")
