"""Check which compiled paths can enter a loop or return a judgment."""

import re

from soundness.driver_flow.mir import only


def require(test, reason):
    if not test:
        raise ValueError(reason)


def check_stack(s):
    g, stack = s.g, s.pending

    def uses(var):
        return [
            (pc, line)
            for pc in g.normal
            for line in g.blocks[pc]
            if re.search(rf"\b{var}\b", line) and not line.startswith("Storage")
        ]

    init = g.find(stack + " = Vec::<judgments::Pending<'_>>::new()")
    for pc, line in uses(stack):
        if pc == init or line.startswith("drop(" + stack + ")"):
            continue
        alias = re.fullmatch(rf"(_\d+) = &mut {stack};", line)
        require(alias is not None, "unrecognized use of the pending stack")
        borrow = alias[1]
        calls = [use for _, use in uses(borrow) if use != line]
        require(
            len(calls) == 1
            and re.match(
                rf"_\d+ = Vec::<judgments::Pending<'_>>::(?:push\(move {borrow}, move _\d+\)|pop\(move {borrow}\)) ->",
                calls[0],
            )
            is not None,
            "pending-stack borrow escapes its push or pop",
        )
    require(
        g.walk(
            0,
            lambda pc: (
                "new"
                if pc == init
                else "loop"
                if pc in {s.outer, s.pop}
                else g.result_class(pc)
            ),
        )
        == {"new"},
        "loop or success before stack initialization",
    )
    require(
        g.walk(
            g.edges[init]["return"],
            lambda pc: (
                "entry"
                if pc == s.outer
                else "pop"
                if pc == s.pop
                else g.result_class(pc)
            ),
        )
        == {"entry"},
        "driver skips initial dispatch",
    )
    entry = only(
        (pc for pc in g.normal if f"{s.current} = move _3;" in g.blocks[pc]),
        "caller operation installation",
    )
    require(
        g.walk(
            g.edges[init]["return"],
            lambda pc: (
                "install"
                if pc == entry
                else "entry"
                if pc == s.outer
                else g.result_class(pc)
            ),
        )
        == {"install"},
        "first operation does not come from the caller",
    )


def check_exits(s):
    g = s.g
    frame_data = f"(({s.popped} as Some).0: typing::judgments::Pending<'_>)"
    require(
        g.origin(s.frame) == frame_data, "inner dispatch uses another pending frame"
    )
    compared = re.search(r"discriminant\((_[0-9]+)\)", g.blocks[s.compared_switch][-2])[
        1
    ]
    require(
        g.origin(compared)
        == f"(({frame_data} as Compared).0: typing::judgments::Compared)",
        "comparison result uses another pending frame",
    )
    writers = {pc: g.result_class(pc) for pc in g.normal if g.result_class(pc)}
    for pc in g.normal:
        for line in g.blocks[pc]:
            if re.search(r"\b_0\b", line):
                require(
                    line.startswith("_0 = ") and pc in writers,
                    "return slot alias or unrecognized write",
                )
    for pc in writers:
        for dst in g.targets(pc):
            finals = g.walk(
                dst,
                lambda i: "exit" if g.blocks[i][-1] == "return;" else g.result_class(i),
            )
            require(
                finals == {"exit"}, f"driver can rewrite a decided result after bb{pc}"
            )
    # Cover paths to the return itself, even if no result was written.
    require(
        g.walk(0, g.result_class) == {"ok", "error"}, "missing success or error path"
    )
    ok = only((i for i in writers if writers[i] == "ok"), "successful return site")
    v = only(
        (
            re.fullmatch(r"_0 = Result::<JudgmentValue, CoreError>::Ok\((.*)\);", line)[
                1
            ]
            for line in g.blocks[ok]
            if line.startswith("_0 = ")
        ),
        "returned judgment",
    )
    require(g.origin(v) == s.value, "success returns a different judgment")
    sw = s.option_switch
    require(
        g.blocks[sw][-2].endswith(f" = discriminant({s.popped});"),
        "return does not inspect the actual pop",
    )
    require(
        g.blocks[sw][-1].startswith(f"switchInt(move {g.blocks[sw][-2].split()[0]})"),
        "pop discriminant ignored",
    )
    require(
        g.blocks[s.frame_switch][-2].endswith(
            f" = discriminant((({s.popped} as Some).0: typing::judgments::Pending<'_>));"
        ),
        "resumption does not inspect the popped frame",
    )
    none = g.edges[sw]["0"]
    require(
        g.walk(none, lambda i: "loop" if i in {s.pop, s.outer} else g.result_class(i))
        == {"ok"},
        "None does not return",
    )

    def cut(i):
        if i == sw:
            return [v for label, v in g.edges[i].items() if label != "0"]
        return None

    require(
        "ok" not in g.walk(0, g.result_class, cut),
        "successful return bypasses an empty pop",
    )
    # Removing the pop must make its discriminator unreachable across all entries.
    require(
        g.walk(
            0,
            lambda i: (
                "pop"
                if i == s.pop
                else "discriminant"
                if i == sw
                else g.result_class(i)
            ),
        )
        == {"pop", "error"},
        "pop result can be read without popping",
    )
    return len(writers) - 1
