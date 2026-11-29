"""Bind the physical leaf rules to the inputs and returned handles in rustc MIR."""

import re

from soundness.driver_flow.envelope import require
from soundness.driver_flow.mir import Graph, driver_body, only
from soundness.driver_flow.signature_mir import State, execute
from soundness.typing.physical import operands


def function(mir, pattern):
    return only(
        re.findall(
            rf"^fn ({pattern}\([^\n]*?\) -> [^\n]+? \{{\n.*?^\}})$",
            mir,
            re.MULTILINE | re.DOTALL,
        ),
        pattern,
    )


def call(g, name):
    return only(
        (
            m
            for pc in g.normal
            for line in g.blocks[pc]
            if (m := re.fullmatch(r"(_\d+) = " + name + r"\((.*?)\) -> \[.*\];", line))
        ),
        name,
    )


def arguments(g, invoked):
    return tuple(g.origin(x) for x in invoked[2].split(", "))


def returns(g, pattern):
    return only(
        (
            m
            for pc in g.normal
            for line in g.blocks[pc]
            if (m := re.fullmatch(pattern, line))
        ),
        pattern,
    )


def scheduled_leaf(drive):
    scheduled = call(drive, "infer_leaf_type")
    arena, context, node = arguments(drive, scheduled)
    clone = re.fullmatch(r"<typing::Context as Clone>::clone\(move (_\d+)\)", context)
    read = re.fullmatch(r"term::TermArena::get\(move (_\d+), move (_\d+)\)", node)
    current = drive.binding("current")
    require(
        arena == "_1"
        and clone
        and drive.origin(clone[1]) == "_2"
        and read
        and drive.origin(read[1]) == arena
        and drive.origin(read[2])
        == f"(({current} as Infer).0: arena::Handle<term::Term>)",
        "scheduled leaf did not read the current inference subject",
    )
    fetch_pc, fetched = only(
        (
            (pc, line.split(" = ", 1)[0])
            for pc in drive.normal
            for line in drive.blocks[pc]
            if f" = {node} -> " in line
        ),
        "scheduled leaf row fetch",
    )
    dispatch = drive.edges[fetch_pc]["return"]
    leaf_pc = only(
        (pc for pc in drive.normal if scheduled[0] in drive.blocks[pc]),
        "scheduled leaf call",
    )
    disc = only(
        (
            line.split(" = ", 1)[0]
            for line in drive.blocks[dispatch]
            if line.endswith(f" = discriminant({fetched});")
        ),
        "classification of the fetched leaf row",
    )
    require(
        drive.blocks[dispatch][-1].startswith(f"switchInt(move {disc}) -> ")
        and drive.edges[dispatch]["otherwise"] == leaf_pc,
        "scheduled leaf did not receive the row selected by dispatch",
    )
    return scheduled


class BindingLookup(State):
    """Follow binding_position and Context::lookup from the physical bindings vector."""

    def __init__(self, position, failure):
        super().__init__(
            {
                "_1": ("typing::Context", "bindings", "arity", "signature"),
                "_2": "arena",
                "_3": "index",
            }
        )
        self.position = position
        self.failure = failure
        self.steps = []
        self.increment = self.amount = None

    def assignment(self, rhs):
        pair = re.fullmatch(r"\((move _\d+), (move _\d+)\)", rhs)
        if pair:
            return ("payload", self.value(pair[1]), self.value(pair[2]))
        return super().assignment(rhs)

    def call(self, name, args):
        def checked(step, expected, value):
            require(args == expected, f"variable {step} operands changed: {args}")
            self.steps.append(step)
            return value

        if name == "Vec::<Handle<Term>>::len":
            return checked("length", ("bindings",), "depth")
        if name == "binding_position":
            checked("position", ("depth", "index"), None)
            caller = self.env
            self.env = {"_1": args[0], "_2": args[1]}
            try:
                return execute(self.position, self)
            finally:
                self.env = caller
        if name == "core::num::<impl u32>::checked_add":
            self.increment = args[1]
            require(type(self.increment) is int, "variable increment is not a literal")
            return checked(
                "add",
                ("index", self.increment),
                ("None",) if self.failure == "add" else ("Some", "distance"),
            )
        if name == "<usize as TryFrom<u32>>::try_from":
            return checked(
                "cast",
                ("distance",),
                ("Err", "range") if self.failure == "cast" else ("Ok", "offset"),
            )
        if name == "Result::<usize, TryFromIntError>::ok":
            require(
                args in ((("Ok", "offset"),), (("Err", "range"),)),
                "variable lookup discarded the checked conversion",
            )
            return ("Some", args[0][1]) if args[0][0] == "Ok" else ("None",)
        if name == "core::num::<impl usize>::checked_sub":
            return checked(
                "subtract",
                ("depth", "offset"),
                ("None",) if self.failure == "subtract" else ("Some", "position"),
            )
        if name == "<Vec<Handle<Term>> as Index<usize>>::index":
            return checked("index", ("bindings", "position"), "stored")
        if name == "shift":
            self.amount = args[3]
            return checked("shift", ("arena", "stored", 0, self.amount), "lifted")
        if name.startswith("Option::<") and name.endswith(">::Some"):
            return ("Some", *args)
        if name.startswith("<Option<") and name.endswith(" as Try>::branch"):
            require(
                len(args) == 1
                and (
                    args[0] == ("None",)
                    or (
                        isinstance(args[0], tuple)
                        and len(args[0]) == 2
                        and args[0][0] == "Some"
                    )
                ),
                "variable lookup branched on a different result",
            )
            return (
                ("Continue", args[0][1])
                if args[0][0] == "Some"
                else ("Break", ("None",))
            )
        if name.startswith("<Option<") and name.endswith(
            " as FromResidual<Option<!>>>::from_residual"
        ):
            require(
                args == (("None",),), "variable lookup returned a different residual"
            )
            return args[0]
        return super().call(name, args)


def binding_operands(lookup, position):
    steps = ["length", "position", "add", "cast", "subtract", "index", "shift"]
    for failure in ("add", "cast", "subtract", None):
        state = BindingLookup(position, failure)
        result = execute(lookup, state)
        expected = ("None",) if failure else ("Some", "lifted")
        visited = steps[: steps.index(failure) + 1] if failure else steps
        require(
            result == expected and state.steps == visited,
            f"wrong variable lookup return or primitive effects on {failure or 'success'}",
        )
    return str(state.increment), str(state.amount)


def analyze(mir, typing, term):
    patterns = {
        "leaf": "infer_leaf_type",
        "lookup": r"typing::<impl [^\n]+>::lookup",
        "position": "binding_position",
        "successor": r"levels::<impl [^\n]+>::successor",
        "empty": "instantiate_levels",
        "public": "infer_type",
    }
    f = {n: Graph(function(mir, r)) for n, r in patterns.items()}
    leaf = f["leaf"]
    increment_index, distance_arg = binding_operands(f["lookup"], f["position"])
    var = call(leaf, r"typing::Context::lookup")
    require(
        arguments(leaf, var) == ("_2", "_1", "((_3 as Variable).0: u32)"),
        "leaf ignored the supplied variable",
    )
    require(
        f"(move {var[1]},"
        in call(leaf, r"Option::<Handle<Term>>::ok_or::<CoreError>")[0],
        "leaf returned another lookup",
    )

    successor = call(f["successor"], r"core::num::<impl u32>::checked_add")
    value, increment = arguments(f["successor"], successor)
    require(
        " as Constant).0: u32)" in value
        and f"(move {successor[1]}, term::Level::Constant)"
        in call(f["successor"], r"Option::<u32>::map::<.*>")[0],
        "literal universe did not return its checked successor",
    )
    use = call(leaf, r"levels::<impl term::Level>::successor")
    require(
        "Sort::level(" in arguments(leaf, use)[0],
        "successor did not use the queried sort",
    )
    require(
        f"(move {use[1]},"
        in call(leaf, r"Option::<term::Level>::ok_or::<CoreError>")[0],
        "sort comparison used another successor",
    )

    wrap = call(leaf, r"Option::<term::Level>::ok_or::<CoreError>")
    unwrapped = returns(
        leaf,
        rf"(_\d+) = <Result<term::Level, CoreError> as Try>::branch\(move {wrap[1]}\) -> \[.*\];",
    )
    level_result = f"(({unwrapped[1]} as Continue).0: term::Level)"
    constructors = [
        m
        for pc in leaf.normal
        for line in leaf.blocks[pc]
        if (m := re.fullmatch(r"(_\d+) = Sort::Type\(move (_\d+)\);", line))
        and leaf.origin(m[2]) == level_result
    ]
    typed = only(constructors, "returned ordinary universe at the computed successor")
    sort_row = returns(leaf, rf"(_\d+) = Term::Sort\(move {typed[1]}\);")
    allocated = returns(
        leaf,
        rf"(_\d+) = term::TermArena::insert\(move _\d+, move {sort_row[1]}\) -> \[.*\];",
    )
    returns(
        leaf, rf"_0 = Result::<Handle<Term>, CoreError>::Ok\(move {allocated[1]}\);"
    )

    index = call(leaf, "Signature::get")
    ordinal = arguments(leaf, index)[1]
    inst = call(leaf, "instantiate_levels")
    inputs = arguments(leaf, inst)
    decl = leaf.binding("declaration")
    require(
        inputs[0] == "_1"
        and inputs[1] == f"((*{decl}).1: arena::Handle<term::Term>)"
        and leaf.origin(decl) == f"(({index[1]} as Some).0: &signature::Declaration)",
        "monomorphic constant selected a different annotation",
    )
    require(
        f"(move {inst[1]},"
        in call(leaf, r"Result::<Handle<Term>, u32>::map_err::<.*>")[0],
        "constant ignored the instantiation result",
    )
    args = call(leaf, r"<Vec<term::Level> as Deref>::deref")
    require(
        leaf.origin(args[1]) == inputs[2]
        and arguments(leaf, args)
        == ("((_3 as Constant).1: std::vec::Vec<term::Level>)",),
        "constant used different universe arguments",
    )
    empty = f["empty"]
    remap = call(empty, "remap")
    route = arguments(empty, remap)
    require(
        remap[1] == "_0" and route[:3] == ("_1", "_2", "const 0_u32"),
        "empty instantiation remapped a different root",
    )
    kind = re.fullmatch(
        r"Remapping::<'_>::Levels \{ arguments: move (_\d+) \}", route[3]
    )
    require(kind and empty.origin(kind[1]) == "_3", "different universe environment")
    dispatch = call(f["public"], "infer_leaf_type")
    require(
        dispatch[1] == "_0" and arguments(f["public"], dispatch)[:2] == ("_1", "_2"),
        "public inference did not forward the actual leaf result",
    )
    drive = Graph(driver_body(mir))
    scheduled = scheduled_leaf(drive)
    tag = returns(
        drive,
        rf"(_\d+) = <Result<Handle<Term>, CoreError> as Try>::branch\(move {scheduled[1]}\) -> \[.*\];",
    )
    delivered = f"(({tag[1]} as Continue).0: arena::Handle<term::Term>)"
    # The shared result register has producers in other arms. Read the actual
    # successful leaf block from its local definition, not a global SSA alias.
    slot = returns(drive, rf"(_\d+) = copy {re.escape(delivered)};")[1]
    block = only(
        (
            drive.blocks[i]
            for i in drive.normal
            if any(f" = copy {delivered};" in x for x in drive.blocks[i])
        ),
        "leaf result block",
    )
    forwarded = only(
        (m[1] for x in block if (m := re.fullmatch(rf"(_\d+) = copy {slot};", x))),
        "leaf payload",
    )
    require(
        any(
            x.endswith(f" = JudgmentValue::Inferred(move {forwarded});") for x in block
        ),
        "driver replaced the returned leaf handle",
    )

    observed = (
        increment_index,
        distance_arg,
        increment.removeprefix("const ").removesuffix("_u32"),
        "*declaration"
        if ordinal == "((_3 as Constant).0: u32)"
        else "0"
        if ordinal == "const 0_u32"
        else ordinal,
    )
    require(
        observed == operands(typing, term),
        "compiled leaf operands disagree with the physical proof",
    )
    return {
        "functions": {n: len(g.blocks) for n, g in f.items()},
        "physical_operands": observed,
    }


def check(mir, typing, term):
    report = analyze(mir, typing, term)
    lookup = function(mir, r"typing::<impl [^\n]+>::lookup")
    shift = call(Graph(lookup), "shift")
    args = shift[2].split(", ")
    args[-1] = "const 0_u32"
    bad = lookup.replace(shift[0], shift[0].replace(shift[2], ", ".join(args)))
    require(lookup != bad, "missing compiled lookup mutation")
    try:
        analyze(mir.replace(lookup, bad), typing, term)
    except ValueError as error:
        require(
            "compiled leaf operands disagree" in str(error),
            "unexpected lookup mutation failure",
        )
    else:
        raise ValueError("compiled driver accepted the wrong binder distance")
    body = driver_body(mir)
    drive = Graph(body)
    current = drive.binding("current")
    field = f"(({current} as Infer).0: arena::Handle<term::Term>)"
    original = drive.binding("operation")
    require(
        body.count("copy " + field + ";") == 1,
        "expected one read of the current Infer payload",
    )
    wrong = body.replace(
        "copy " + field + ";",
        f"copy (({original} as Infer).0: arena::Handle<term::Term>);",
    )
    try:
        scheduled_leaf(Graph(wrong))
    except ValueError as error:
        require(
            "current inference subject" in str(error),
            "unexpected scheduled subject mutation failure",
        )
    else:
        raise ValueError("scheduled leaf accepted the original operation's payload")
    report["negative_control"] = "shift at distance zero"
    report["scheduled_subject_control"] = (
        "original operation in place of current inference"
    )
    return report
