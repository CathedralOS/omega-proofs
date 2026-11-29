"""Generate the ordinary Pi and lambda inference programs from the compiled pending frames."""

from soundness.driver_flow.envelope import require
from soundness.driver_flow.mir import Graph, driver_body, only
from soundness.driver_flow.schedule import Schedule
from soundness.typing.compiled_binders import compiled_results


def instructions(mir, typing, term):
    g = Graph(driver_body(mir))
    s = Schedule(g, typing, term)
    values, tests = compiled_results(s, typing, term)
    for pc, events in values.events.items():
        stack = tuple(e for e in s.events[pc] if e[0] in ("save", "bind", "truncate", "run"))
        require(not (stack and events), "review the order of effects sharing a MIR block")
        values.events[pc] = stack + events

    result = {}
    for kind, domain, body in (("Pi", "FormationDomain", "FormationCodomain"),
                               ("Lambda", "LambdaDomain", "LambdaBody")):
        expected = (("run", "Infer", (kind + ".0",)), ("dispatch",))
        require(values.dispatch("Infer", kind) == {expected}, "binder did not infer its domain first")
        start, _, _ = only(s.dispatch("Infer", kind), kind + " fields")
        domain_key, body_key = kind + ".0", kind + ".1"
        tag = ("Formation::Pi",) if kind == "Pi" else ()
        require(start == ("push", domain, (*tag, domain_key, body_key)), "saved the wrong binder children")
        resume = only(s.resume(domain), domain + " frame")
        saved = only((e[1] for e in resume if e[0] == "save"), "binding count")
        saved_fields = (("FormationDomain.0", "FormationDomain.2", "Continue.0") if kind == "Pi"
                        else ("LambdaDomain.0",))
        require(("push", body, (*saved_fields, saved)) in resume, "body frame lost the binding count")
        code = ["inferDomain"]
        for frame, is_domain in ((domain, True), (body, False)):
            routes = {pc: s.arm(pc, "Pending", frame) for pc in (s.frame_switch, s.inner_switch)}
            if frame == "FormationCodomain":
                routes.update({pc: g.edges[pc]["0"] for pc in tests.values()})
            paths = values.segments(s.frame_switch, routes, include_errors=True)
            target = "dispatch" if is_domain else "pop"
            success = only((p for p in paths if p[-1] == (target,)), frame + " success")
            failures = paths - {success}
            if frame == "LambdaBody":
                require(not failures, "lambda body acquired a new refusal")
            else:
                require(failures == {(success[0], ("refuse",))} and success[0][0] == "sort",
                        "sort refusal must leave before changing the local bindings or allocating")
                # The error return carries the very residual from the callback.
                call_pc = only((pc for pc, events in values.events.items() if success[0] in events), "sort call")
                call = g.blocks[call_pc][-1].split(" = ")[0]
                branch_pc = g.edges[call_pc]["return"]
                branch = g.blocks[branch_pc][-1]
                require("as Try>::branch(" in branch and g.origin(branch.split(" = ")[0]).endswith(f"(move {call})"),
                        "wrong sort result split")
                branch_value = branch.split(" = ")[0]
                test = g.edges[branch_pc]["return"]
                require(f"discriminant({branch_value})" in " ".join(g.blocks[test]), "wrong sort success test")
                error = g.edges[test]["1"]
                line = g.blocks[error][-1]
                require("::from_residual(" in line and
                        g.origin(line.split("::from_residual(")[1].split(")")[0]) ==
                        f"(({branch_value} as Break).0: std::result::Result<!, typing::CoreError>)",
                        "sort failure lost the callback error")

            for op, *args in success:
                if op == "sort":
                    code.append("sortDomain" if is_domain else "sortBody")
                elif op in ("save", "bind", "truncate"):
                    if op == "bind":
                        field = "FormationDomain.1" if kind == "Pi" else "LambdaDomain.0"
                        require(args == [field], "pushed a different annotation")
                    if op == "truncate":
                        field = "FormationCodomain.3" if kind == "Pi" else "LambdaBody.1"
                        require(args == [field], "restored a different saved prefix")
                    code.append(op)
                elif op == "run":
                    expected_body = "FormationDomain.2" if kind == "Pi" else "LambdaDomain.1"
                    require(args == ["Infer", (expected_body,)], "did not schedule the saved body")
                    code.append("inferBody")
                elif op == "insert sort":
                    code.append("insertSort")
                elif op == "insert pi":
                    code.append("insertPi")
                elif op == "deliver":
                    code.append("deliver")
                else:
                    require(op in ("save domain sort", "max", "form sort", "set result", "dispatch", "pop"),
                            f"unhandled binder operation {op}")
        result[kind] = code
    return result


LINES = {
    "inferDomain": "let x ← child ops ids[a.val]",
    "sortDomain": "let i ← sort ops ids[a.val] x",
    "save": "let saved ← depth",
    "bind": "push a",
    "inferBody": "let y ← child ops b",
    "sortBody": "let j ← sort ops b y",
    "truncate": "restore saved",
    "insertSort": "let k ← insert ops (.sort (max i j))",
    "insertPi": "let k ← insert ops (.pi ids[a.val] y)",
    "deliver": "return k",
}


def render(mir, typing, term, template):
    for kind, ops in instructions(mir, typing, term).items():
        lines = [LINES[op] for op in ops]
        if kind == "Lambda":
            lines = [line.replace("let i ←", "let _ ←") for line in lines]
        template = template.replace("@@" + kind.upper() + "@@", "\n".join("  " + line for line in lines))
    return template


def check(run, compiler, directory, mir):
    from soundness.ground.declarations import KERNEL
    from soundness.strengthening.grant_consistency_check import check_module, reject_in_theorem

    kernel = compiler / KERNEL
    typing = (kernel / "typing.rs").read_text(encoding="utf8")
    term = (kernel / "term.rs").read_text(encoding="utf8")
    template = (directory.parent / "driver_flow/BinderProgram.lean.in").read_text(encoding="utf8")
    program = render(mir, typing, term, template)
    status, log = run("BinderProgram", program)
    if status or "sorryAx" in log:
        raise RuntimeError(log)
    ns = "Omega.Strengthening.Runtime.BinderExecution."
    source = check_module(run, "BinderExecution", {
        ns + "head_agrees": ("propext",),
        ns + "typed": ("propext", "Classical.choice", "Quot.sound"),
        **{ns + f: ("propext", "Quot.sound") for f in ("observed", "refused_domain", "refused_codomain", "refused_body_child")},
    }, directory)
    recursive = check_module(run, "RecursiveBinder", {
        "Omega.Strengthening.Runtime.RecursiveBinder." + name: ("propext", "Quot.sound")
        for name in ("returned", "observed")
    }, directory)
    reject_in_theorem(run, recursive, "LoseBinderEffects", "some (.ok k ⟨hs,some last⟩)",
                      "some (.ok k ⟨hs,some initial⟩)", "returned")
    reject_in_theorem(run, source, "RestoreBeforeRefusal", "⟨hs ++ [a],final⟩", "⟨hs,final⟩", "refused_codomain")

    # Redirect the actual codomain callback's Err arm to its Ok continuation.
    body = driver_body(mir)
    g = Graph(body)
    schedule = Schedule(g, typing, term)
    values, _ = compiled_results(schedule, typing, term)
    call_pc = only((pc for pc, ev in values.events.items()
                    if ("sort", "FormationCodomain.1", "child result") in ev), "codomain exposure")
    branch = g.edges[call_pc]["return"]
    test = g.edges[branch]["return"]
    switch = g.blocks[test][-1]
    old, success = g.edges[test]["1"], g.edges[test]["0"]
    changed = switch.replace(f"1: bb{old},", f"1: bb{success},")
    require(changed != switch and body.count(switch) == 1, "missing sort refusal control")
    try:
        instructions(mir.replace(body, body.replace(switch, changed)), typing, term)
    except ValueError as error:
        require("sort refusal" in str(error), f"unexpected error for skipped refusal: {error}")
    else:
        raise ValueError("binder continued after its sort callback failed")
