"""Check the complete continuation scheduler emitted by the pinned Rust compiler."""

import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

from soundness.driver_flow import application_miss, check_formed, compare_heads, head_program, pi_comparison, strict_public
from soundness.driver_flow.application_values import check_application
from soundness.driver_flow.cache import check_cache
from soundness.driver_flow.certify import lean_rules, rules
from soundness.driver_flow.comparison_callbacks import callback_summary, summarize
from soundness.driver_flow.envelope import require
from soundness.driver_flow.handle_values import check_values
from soundness.driver_flow.handoffs import handoffs
from soundness.driver_flow.mir import Graph, compile_mir, driver_body, only
from soundness.driver_flow.root_check import check_root
from soundness.driver_flow.schedule import Schedule
from soundness.driver_flow.scopes import lean_scopes
from soundness.ground.declarations import KERNEL
from soundness.typing.compiled_binders import check as compiled_binders
from soundness.typing.compiled_leaf import check as compiled_leaves
from soundness.typing.compiled_universes import check as compiled_universes

HERE = Path(__file__).resolve().parent


def project(body, typing, term, callback):
    g = Graph(body)
    s = Schedule(g, typing, term)
    rows, profiles = rules(s)
    check_cache(s)
    handoffs(s)
    scoped = lean_scopes(s, profiles, callback)
    source = "import Scopes\n" + lean_rules(rows) + scoped
    return (
        s,
        source,
        {
            "blocks": len(g.blocks),
            "normal_blocks": len(g.normal),
            "channels": len(rows),
            "distinct_sources": len(profiles),
            "error_writes": sum(g.result_class(i) == "error" for i in g.normal),
        },
    )


def change_block(body, s, pc, edit):
    header = f"    bb{pc}: {{\n"
    start = body.index(header) + len(header)
    end = body.index("\n    }", start)
    before = body[start:end]
    after = edit(before)
    require(before != after, "mutation did not change compiled block")
    return body[:start] + after + body[end:]


def controls(body, s):
    g = s.g
    pc = s.option_switch
    here = g.edges[pc]
    yield (
        "return_with_parent",
        change_block(
            body, s, pc, lambda b: b.replace(f"1: bb{here['1']}", f"1: bb{here['0']}")
        ),
        "resumption does not inspect the popped frame",
    )
    pi = only(
        (i for i in g.normal if any("Formation::Pi" in line for line in g.blocks[i])),
        "Pi dispatch",
    )
    push = only(
        (line for line in g.blocks[pi] if ">::FormationDomain {" in line),
        "Pi frame constructor",
    )
    operands = re.search(r"domain: move (_\d+), codomain: move (_\d+)", push)
    yield (
        "pi_wrong_codomain",
        change_block(
            body,
            s,
            pi,
            lambda b: b.replace(
                "codomain: move " + operands[2], "codomain: move " + operands[1]
            ),
        ),
        "Pi inference scheduled different children",
    )
    site = only(
        (i for i in g.normal if ("truncate", "LambdaBody.1") in s.events[i]),
        "lambda binder restore",
    )
    yield (
        "restore_to_zero",
        change_block(
            body,
            s,
            site,
            lambda b: re.sub(
                r"(>>::truncate\(move _\d+, )move _\d+", r"\g<1>const 0_usize", b
            ),
        ),
        "LambdaBody can resume without truncating",
    )
    start = s.arm(s.frame_switch, "Pending", "CheckScope")
    dest = only(
        g.walk(
            start,
            lambda i: i if ("deliver", "Checked") in s.events[i] else g.result_class(i),
        ),
        "completed check",
    )
    yield (
        "checked_as_conversion",
        change_block(
            body,
            s,
            dest,
            lambda b: b.replace(
                " = JudgmentValue::Checked;", " = JudgmentValue::Converted(const true);"
            ),
        ),
        "lean",
    )


def callback_controls(callback):
    for body_name, label in (
        ("resume", "ClearBindingsOnResume"),
        ("enter_heads", "ClearBindingsInHeadComparison"),
    ):
        original = callback.bodies[body_name]
        changed, hits = re.subn(
            r"Vec::<Handle<Term>>::push\(move (_\d+), move _\d+\)",
            r"Vec::<Handle<Term>>::truncate(move \1, const 0_usize)",
            original,
            count=1,
        )
        require(hits == 1, "comparison binder write was not found")
        yield label, {**callback.bodies, body_name: changed}


def run_lean(lean, out, name, source, expect=None):
    path = out / (name + ".lean")
    path.write_text(source, encoding="utf8")
    env = dict(os.environ, LEAN_PATH=str(out.resolve()))
    proc = subprocess.run(
        [str(lean), "-DwarningAsError=true", "-o", name + ".olean", path.name],
        cwd=out,
        env=env,
        capture_output=True,
        text=True,
        encoding="utf8",
    )
    log = proc.stdout + proc.stderr
    (out / (name + ".log")).write_text(log, encoding="utf8")
    if expect:
        require(
            proc.returncode != 0 and expect in log,
            "mutation did not fail at " + expect + ": " + log,
        )
    else:
        require(
            proc.returncode == 0 and "sorryAx" not in log,
            "Lean did not certify " + name + ": " + log,
        )
    return log


def check(lean, compiler, out):
    out.mkdir(parents=True, exist_ok=True)
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    mir = compile_mir(compiler)
    return check_mir(lean, out, typing, term, mir)


def check_mir(lean, out, typing, term, mir):
    callback = callback_summary(mir)
    body = driver_body(mir)
    (out / "driver.mir").write_text("fn " + body + "\n", encoding="utf8")
    s, source, report = project(body, typing, term, callback)
    for name in ("Scheduler", "Scopes"):
        run_lean(lean, out, name, (HERE / (name + ".lean")).read_text(encoding="utf8"))
    log = run_lean(lean, out, "Compiled", source)
    report["application_operands"] = check_application(
        lean, out, s, body, typing, term, run_lean, change_block
    )
    report["application_miss"] = application_miss.check(lean, out, s, body, typing, term, run_lean, change_block)
    report["inference_handles"] = check_values(
        lean, out, s, body, typing, term, mir, run_lean, change_block
    )
    report["pi_comparison"] = pi_comparison.check(lean, out, mir, typing, term, run_lean, s)
    report["comparison_heads"] = compare_heads.check(lean, out, mir, typing, term, run_lean)
    report["strict_public"] = strict_public.check(lean, out, s, mir, body, typing, term, run_lean)
    report["ordinary_head_routes"] = head_program.check(lean, out, mir, term, run_lean)
    report["check_formed"] = check_formed.check(lean, out, s, body, typing, term, mir, run_lean, change_block)
    report["root_check"] = check_root(lean, out, s, body, typing, term, mir, run_lean, change_block)
    for theorem in (
        "DriverFlow.Compiled.returned",
        "DriverFlow.Compiled.resumed",
        "DriverScope.Compiled.returned_bindings",
        "DriverScope.Compiled.callback_growth",
    ):
        require(
            f"'Omega.{theorem}' depends on axioms: [propext, Quot.sound]"
            in log.splitlines(),
            "unexpected axioms",
        )
    report["ordinary_leaf_handles"] = compiled_leaves(mir, typing, term)
    report["universe_argument_handles"] = compiled_universes(mir)
    report["ordinary_binder_handles"] = compiled_binders(mir, typing, term, s)
    report["comparison_callbacks"] = callback.counts
    report["comparison_binding_writes"] = callback.branches
    for name, function in callback.bodies.items():
        (out / ("comparison_" + name + ".mir")).write_text(
            "fn " + function + "\n", encoding="utf8"
        )
    report["driver_sha256"] = hashlib.sha256(body.encode()).hexdigest()
    report["controls"] = {}
    for name, changed, expected in controls(body, s):
        if expected == "lean":
            _, bad, _ = project(changed, typing, term, callback)
            run_lean(
                lean,
                out,
                "WrongReturn",
                bad,
                "Tactic \x60decide\x60 proved that the proposition",
            )
        else:
            try:
                project(changed, typing, term, callback)
            except ValueError as error:
                require(expected in str(error), f"{name}: incorrect failure: {error}")
            else:
                raise ValueError(f"{name}: accepted a changed scheduler")
        report["controls"][name] = expected
    for name, changed in callback_controls(callback):
        bad_callback = summarize(changed)
        require(("clear",) in bad_callback.branches, "mutation lost the write")
        _, bad, _ = project(body, typing, term, bad_callback)
        run_lean(lean, out, name, bad, "Tactic `decide` proved that the proposition")
        report["controls"][name] = "compiled comparison can clear the binding prefix"
    (out / "report.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf8"
    )
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--out", type=Path, default=Path(".out/driver-flow"))
    args = parser.parse_args()
    print(json.dumps(check(args.lean, args.compiler, args.out), indent=2))
