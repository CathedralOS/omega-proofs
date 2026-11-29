"""Observe one stock check of the polymorphic identity and the scope of every variable return."""

import argparse
import itertools
import json
import shutil
import subprocess
import tempfile
from dataclasses import asdict, dataclass, replace
from pathlib import Path

import verify
from soundness.arena_tree import cache_journal as journal
from soundness.arena_tree import current_observer as current
from soundness.arena_tree import scheduler_observer as scheduler
from soundness.arena_tree import scope_observer as scope

HERE = Path(__file__).resolve().parent
require = journal.require
CURRENT = "c743869f90d4947077b25beef06319d0c6d82036"
UPDATED = "3920009ee56c79107fff458c418b37316bd48e56"
OPEN = "open_identity"
CLOSED = "closed_dependent"


@dataclass(frozen=True)
class Open:
    event: int
    lookup: scope.Lookup


@dataclass(frozen=True)
class Variable:
    event: int
    index: int
    position: int
    distance: int
    stored: current.Key
    output: current.Key
    bindings: tuple[current.Key, ...]
    before: dict
    after: dict


@dataclass(frozen=True)
class Wire:
    witness: current.Key
    goal: current.Key
    declaration_count: int
    granted: tuple[int, ...]
    used: tuple[int, ...]
    caller_goal: current.Key
    caller_rows: dict
    caller_key: bytes
    wrong_goal: current.Key
    wrong_rows: dict
    wrong_key: bytes


@dataclass(frozen=True)
class Capture:
    roots: tuple
    entry: current.Endpoint
    exit: current.Endpoint
    events: tuple
    return_rows: tuple
    return_summaries: tuple
    opens: tuple[Open, ...]
    variables: tuple[Variable, ...]
    base: tuple
    run: scheduler.Run
    wire: Wire | None = None


def scratch(compiler, work):
    kernel = current.scratch_kernel(compiler, work, carrier_first=False)
    typing = kernel / "typing.rs"
    source = typing.read_text(encoding="utf8")
    source = scope.replace_once(
        source, "    fn scheduler_enabled()", "    pub(super) fn scheduler_enabled()"
    )
    source = scope.replace_once(
        source,
        "        Some(shift(arena, stored, 0, distance))",
        """
        if judgments::scheduler_enabled() {
            println!("open shift before {}",arena.len());
            arena.observed_current_dump_rows();
        }
        let output = shift(arena, stored, 0, distance);
        if judgments::scheduler_enabled() {
            use std::fmt::Write;
            println!("open shift after {}",arena.len());
            arena.observed_current_dump_rows();
            let h = |k: TermHandle| format!("{}:{}", k.arena_index(), k.generation());
            let mut report = format!("open variable {index} {position} {distance} {} {}",h(stored),h(output));
            for &k in &self.bindings { write!(report," {}",h(k)).unwrap(); }
            println!("{report}");
        }
        Some(output)""",
    )
    typing.write_text(source, encoding="utf8")
    return kernel


def client(observed, *, collapsed=False, wire=False, fixture=OPEN):
    ordinary = (HERE / scope.SOURCE).read_text(encoding="utf8")
    helpers = ordinary[: ordinary.index("fn declaration_case()")]
    helpers = helpers.replace('include!("binder_writes.rs");', "")
    program = (HERE / "open_returns.rs.in").read_text(encoding="utf8")
    require(fixture in (OPEN, CLOSED), "unknown public check fixture")
    program = scope.replace_once(
        program,
        "@@TYPES@@",
        (HERE / f"{fixture}_types.rs.in").read_text(encoding="utf8"),
    )
    if wire:
        request = (
            (HERE / "open_returns_wire.rs.in")
            .read_text(encoding="utf8")
            .replace(
                "@@IDENTITY@@",
                "polymorphic-identity"
                if fixture == OPEN
                else "closed-dependent-identity",
            )
        )
        request = scope.replace_once(
            request,
            "@@CALLER@@",
            (HERE / f"{fixture}_caller.rs.in").read_text(encoding="utf8"),
        )
        program = scope.replace_once(
            program,
            "@@END@@",
            "@@END@@\n" + request,
        )
    if collapsed:
        call = "mathematical_kernel::check_type(&mut arena, &context, witness, goal, &mut budget)"
        program = (
            program[: program.index(call)]
            + f"""
    let error = {call}.unwrap_err();
    let CoreError::TypeMismatch {{ expected, actual }} = error else {{ panic!("unexpected refusal: {{error:?}}") }};
    assert_eq!((expected, actual), (one, u));
    println!("open collapsed mismatch {{}} {{}}",key(expected),key(actual));
}}
"""
        )
    dump = (HERE / "current_heap.rs.in").read_text(encoding="utf8") if observed else ""
    return (
        "#![allow(unused_imports,dead_code)]\n"
        + helpers
        + dump
        + program.replace(
            "@@BEGIN@@",
            """
    current_dump(&arena,&context,"entry",witness,goal,&budget);
    TermArena::observe_scheduler(true);"""
            if observed
            else "",
        ).replace(
            "@@END@@",
            """
    TermArena::observe_scheduler(false);
    current_dump(&arena,&context,"exit",witness,goal,&budget);"""
            if observed
            else "",
        )
    )


def measure(compiler, out, *, fixture=OPEN):
    revision, tree = subprocess.check_output(
        ["git", "-C", compiler, "rev-parse", "HEAD", f"HEAD:{scope.KERNEL.as_posix()}"],
        text=True,
    ).splitlines()
    require(
        revision in (current.RESTORED, CURRENT, UPDATED)
        and tree == current.KERNEL_TREE,
        "unexpected compiler revision for the open variable check",
    )
    subprocess.run(
        [
            "git",
            "-C",
            compiler,
            "diff",
            "--quiet",
            "HEAD",
            "--",
            scope.KERNEL,
            "source-rust/foundation/arena",
            "source-rust/subsystems/compiler/psi/artifact/wire",
            "source-rust/subsystems/compiler/foundation/semantic-records",
        ],
        check=True,
    )
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as td:
        work = Path(td)
        copy = scratch(compiler, work)
        for name, kernel in (
            ("public", compiler / scope.KERNEL),
            ("observed", copy),
            ("collapsed" if fixture == OPEN else "scoped-closed", copy),
            ("wire", compiler / scope.KERNEL),
        ):
            if name == "collapsed":
                # Keep the queried term, generations, true interner and every write.
                # Only reads in a nonzero scope use the wrong binder stack's ID.
                typing = kernel / "typing.rs"
                altered = scope.replace_once(
                    typing.read_text(encoding="utf8"),
                    "self.types.get(&(scope, term)).copied()",
                    "self.types.get(&(InferenceScope(1), term)).copied()",
                )
                typing.write_text(altered, encoding="utf8")
            if name == "scoped-closed":
                # Make closed terms look open under every binder. The valid proof
                # still passes, but its two dependent Pi lookups must now miss.
                typing = kernel / "typing.rs"
                old = "let closed = arena.required_bindings(term) == Some(0);"
                altered = scope.replace_once(
                    typing.read_text(encoding="utf8"),
                    old,
                    old[:-1] + " && context.bindings.is_empty();",
                )
                typing.write_text(altered, encoding="utf8")
            p = work / name
            p.mkdir()
            shutil.copyfile(HERE / "ordinary_row.rs", p / "ordinary_row.rs")
            (p / "client.rs").write_text(
                client(
                    name in ("observed", "scoped-closed"),
                    collapsed=name == "collapsed",
                    wire=name == "wire",
                    fixture=fixture,
                ),
                encoding="utf8",
            )
            deps = ""
            if name == "wire":
                base = compiler / "source-rust/subsystems/compiler"
                deps = (
                    f'terminal-wire={{path="{(base / "psi/artifact/wire").as_posix()}"}}\n'
                    f'semantic-vocabulary={{path="{(base / "foundation/semantic-records").as_posix()}"}}\n'
                )
            (p / "Cargo.toml").write_text(
                '[package]\nname="open-variable-returns"\nversion="0.1.0"\nedition="2024"\n[dependencies]\n'
                + f'arena={{path="{(compiler / "source-rust/foundation/arena").as_posix()}"}}\n'
                + f'mathematical-kernel={{path="{kernel.as_posix()}"}}\n'
                + deps
                + '[[example]]\nname="open"\npath="client.rs"\n',
                encoding="utf8",
            )
            log = verify.run(
                [
                    "mbx",
                    "run",
                    "--offline",
                    "--quiet",
                    "--manifest-path",
                    p / "Cargo.toml",
                    "--target-dir",
                    HERE.parents[1] / "receiver/target",
                    "--example",
                    "open",
                ],
                cwd=compiler,
            )
            (out / f"{name}.log").write_text(log, encoding="utf8")


def aligned_scopes(base, opened):
    previous = []
    for record in opened:
        s = record.lookup
        require(
            s.edges[: len(previous)] == previous, "scope lookup changed an earlier edge"
        )
        require(
            s.stack == [*base, *(h for h, _ in s.active)],
            "scope has the wrong active bindings",
        )
        parent = 0
        for h, assigned in s.active:
            require(
                0 < assigned <= len(s.edges)
                and s.edges[assigned - 1] == (assigned, parent, h),
                "scope path does not follow its physical edges",
            )
            parent = assigned
        require(s.scope == parent, "returned scope differs from active path")
        previous = s.edges


def capture_session(public, observed):
    lines = observed.splitlines()
    base, _, _ = journal.replay_forest(
        [l for l in lines if l.startswith((scope.MARK, journal.MARK))]
    )
    endpoints, events, opened, variables, returned, ordinary = {}, [], [], [], [], []
    all_heaps = []
    return_summaries = []
    lookup, shifts = None, {}
    at = 0
    while at < len(lines):
        line = lines[at]
        if line.startswith("current dump "):
            phase, endpoint, at = current.read_dump(lines, at)
            require(phase not in endpoints, "duplicate physical endpoint")
            endpoints[phase] = endpoint
            all_heaps.append((endpoint.rows, endpoint.summaries))
            continue
        if line.startswith("current return "):
            recorded, rows, summaries, at = current.read_return(lines, at)
            e = events[-1]
            require(
                recorded == (e.kind, e.key, e.result) and e.kind in ("hit", "after"),
                "return heap names another cache result",
            )
            returned.append(rows)
            return_summaries.append(summaries)
            all_heaps.append((rows, summaries))
            continue
        if line.startswith("open shift "):
            _, _, phase, count = line.split()
            require(
                phase in ("before", "after") and phase not in shifts,
                "duplicate shift phase",
            )
            rows, metadata, at = current.read_cells(
                lines, at + 1, journal.number(count)
            )
            shifts[phase] = rows
            all_heaps.append((rows, metadata))
            continue
        if line.startswith("open variable "):
            _, _, idx, pos, dist, stored, result, *stack = line.split()
            e = events[-1]
            require(
                e.kind == "miss"
                and tuple(map(journal.handle, stack)) == e.bindings
                and list(shifts) == ["before", "after"],
                "lookup did not belong to fresh variable inference",
            )
            v = Variable(
                len(events) - 1,
                *map(journal.number, (idx, pos, dist)),
                *map(journal.handle, (stored, result)),
                e.bindings,
                shifts["before"],
                shifts["after"],
            )
            require(
                v.before.get(e.key[1]) == ("var", (v.index,))
                and v.distance == v.index + 1
                and v.position + v.distance == len(v.bindings)
                and v.bindings[v.position] == v.stored,
                "variable selected the wrong physical annotation",
            )
            tag, args = v.before[v.stored]
            if tag == "univ" or (tag == "pi" and all_heaps[-2][1][v.stored][0] == 0):
                require(
                    v.output == v.stored and v.after == v.before,
                    "shift changed a closed annotation",
                )
            else:
                require(
                    tag == "var"
                    and v.output not in v.before
                    and v.after
                    == {**v.before, v.output: ("var", (args[0] + v.distance,))},
                    "shift did not allocate the lifted variable",
                )
            variables.append(v)
            shifts = {}
        elif line.startswith(scope.MARK + "lookup "):
            require(lookup is None, "unconsumed open lookup")
            lookup = scope.snapshot(line)
        elif line.startswith(journal.MARK):
            e = journal.event(line)
            if lookup is not None:
                require(
                    e.kind in ("hit", "miss")
                    and (e.key, e.bindings)
                    == ((lookup.scope, lookup.subject), tuple(lookup.stack)),
                    "scope and cache disagree",
                )
                opened.append(Open(len(events), lookup))
                lookup = None
            if e.kind in ("after", "hit"):
                require(
                    lines[at + 1].startswith("current return "),
                    "missing cache return heap",
                )
            events.append(e)
        elif not line.startswith(
            ("mbx[", "current state ", "current compare ", scope.MARK, scheduler.MARK)
        ):
            ordinary.append(line)
        at += 1
    require(
        ordinary == [l for l in public.splitlines() if not l.startswith("mbx[")],
        "observation changed the public check output",
    )
    require(
        list(endpoints) == ["entry", "exit"] and not shifts and lookup is None,
        "unfinished physical check",
    )
    entry, exit = endpoints.values()
    (roots,) = (
        scope.keys(l.split()[2:]) for l in ordinary if l.startswith("open roots ")
    )
    witness, goal = entry.witness, entry.goal
    require(
        (exit.witness, exit.goal) == (witness, goal)
        and not base
        and entry.declarations == exit.declarations == (),
        "changed public check, signature or context",
    )

    def header(phase, e):
        return f"open {phase} {len(e.rows)} {e.budget}"

    require(
        header("entry", entry) in ordinary and header("checked", exit) in ordinary,
        "public positive or negative endpoint changed",
    )
    yes = scheduler.Atom("checked", ())
    run = scheduler.session(
        lines,
        scheduler.Atom("Check", (f"{witness[0]}:{witness[1]}", f"{goal[0]}:{goal[1]}")),
        yes,
    )
    for (rows, sums), (later, metadata) in itertools.pairwise(all_heaps):
        require(
            all(
                later.get(h) == row and metadata.get(h) == sums[h]
                for h, row in rows.items()
            ),
            "a measured physical row changed",
        )
    aligned_scopes(base, opened)
    records = {o.event: o.lookup for o in opened}
    lookups = [(i, e) for i, e in enumerate(events) if e.kind in ("hit", "miss")]
    ticks = [s for s in run.snapshots if s.point.tag == "Infer"]
    for (i, e), tick in zip(lookups, ticks, strict=True):
        require(
            tick.closed == (i not in records) and tick.scope == e.key[0],
            "closure and scope evidence disagree",
        )
    varsites = [
        i for i, e in lookups if e.kind == "miss" and exit.rows[e.key[1]][0] == "var"
    ]
    require(
        varsites == [v.event for v in variables],
        "missing physical variable computation",
    )
    for v in variables:
        e = events[v.event]
        require(
            all(
                store.kind == phase
                and store.key == e.key
                and store.result == v.output
                and store.bindings == v.bindings
                for store, phase in zip(
                    events[v.event + 1 : v.event + 3], ("before", "after"), strict=True
                )
            ),
            "cache did not store the returned shift handle",
        )
    return Capture(
        tuple(roots),
        entry,
        exit,
        tuple(events),
        tuple(returned),
        tuple(return_summaries),
        tuple(opened),
        tuple(variables),
        base,
        run,
    )


def capture(public, observed, wire_output=None):
    case = capture_session(public, observed)
    u, zero, one, body_type, goal, body, witness = case.roots
    fixture = {
        u: ("univ", (0,)),
        zero: ("var", (0,)),
        one: ("var", (1,)),
        body_type: ("pi", (zero, one)),
        goal: ("pi", (u, body_type)),
        body: ("lam", (zero, zero)),
        witness: ("lam", (u, body)),
    }
    require(
        case.entry.rows == fixture
        and (case.entry.witness, case.entry.goal) == (witness, goal),
        "physical roots are not the closed polymorphic identity",
    )
    require(
        f"open mismatch {one[0]} {one[1]} {u[0]} {u[1]}" in public.splitlines(),
        "changed bad-witness type mismatch",
    )
    lookups = [(i, e) for i, e in enumerate(case.events) if e.kind in ("miss", "hit")]
    variables = case.variables
    varzero = [
        (e.kind, e.key[0], e.bindings, e.result) for _, e in lookups if e.key[1] == zero
    ]
    require(
        varzero
        == [("miss", 1, (u,), None), ("hit", 1, (u,), u), ("miss", 2, (u, zero), None)]
        and any(
            v.bindings == (u, zero)
            and v.stored == zero
            and v.output != u
            and v.after[v.output] == ("var", (1,))
            for v in variables
        ),
        "check did not distinguish the same open variable under two binders",
    )
    if wire_output is not None:
        wire = wire_capture(public, wire_output, witness, goal)
        verify_request(wire, case.entry, goal)
        case = replace(case, wire=wire)
    return case


def run(compiler, out):
    compiler, out = Path(compiler).resolve(), Path(out).resolve()
    measure(compiler, out)
    public, observed = (
        (out / f"{n}.log").read_text(encoding="utf8") for n in ("public", "observed")
    )
    result = capture(public, observed, (out / "wire.log").read_text(encoding="utf8"))
    controls(public, observed)
    bad = (out / "collapsed.log").read_text(encoding="utf8").splitlines()
    expected, actual = result.roots[2], result.roots[0]
    require(
        f"open collapsed mismatch {expected[0]} {expected[1]} {actual[0]} {actual[1]}"
        in bad,
        "wrong-scope compiled cache failed to distinguish the two annotations",
    )
    (out / "capture.json").write_text(
        json.dumps(save(result), indent=2) + "\n", encoding="utf8"
    )
    return result


def wire_capture(public, output, witness, goal):
    def clean(log):
        return [l for l in log.splitlines() if not l.startswith("mbx[")]

    lines = clean(output)
    (begin,) = [i for i, l in enumerate(lines) if l.startswith("open wire begin ")]
    (end,) = [i for i, l in enumerate(lines) if l == "open wire end"]
    require(
        begin < end and lines[:begin] + lines[end + 1 :] == clean(public),
        "wire check changed the stock identity fixture",
    )
    args = lines[begin].split()[3:]
    w, g = scope.keys(args[:4])
    require(
        (w, g) == (witness, goal) and args[4:] == ["0", "0", "0"],
        "wire proof changed check roots, signature or grant set",
    )
    at = begin + 1

    def read_request(verdict):
        nonlocal at
        parts = lines[at].split()
        require(
            parts[:3] == ["open", "wire", verdict] and len(parts) == 6,
            "unexpected public wire verdict",
        )
        (root,) = scope.keys(parts[3:5])
        key = bytes.fromhex(parts[5])
        cells = {}
        at += 1
        while at < end and lines[at].startswith("physical row "):
            _, _, slot, gen, *row = lines[at].split()
            (h,) = scope.keys((slot, gen))
            require(h not in cells, "repeated caller row")
            cells[h] = current.named_heap.parse_row(row)
            at += 1
        require(key and root in cells and root != goal, "lost independent caller goal")
        return root, cells, key

    accepted, other = (
        read_request(verdict) for verdict in ("accepted", "KernelCarrierMismatch")
    )

    require(
        at == end and accepted[2] != other[2] and accepted[0] != other[0],
        "wire changed requests or their canonical keys",
    )
    return Wire(w, g, 0, (), (), *accepted, *other)


def request_tree(cells, root):
    """Decode the rows emitted by the independent caller, visiting shared children in either context."""
    seen = set()

    def read(h, path):
        require(h in cells and h not in path, "invalid physical request tree")
        tag, args = cells[h]
        seen.add(h)
        if tag in ("univ", "var"):
            return tag, args[0]
        require(tag == "pi", "unexpected requested theorem constructor")
        return tag, *(read(k, path | {h}) for k in args)

    term = read(root, set())
    return term, seen


def verify_request(wire, entry, goal):
    real, _ = request_tree(entry.rows, goal)
    caller, seen = request_tree(wire.caller_rows, wire.caller_goal)
    wrong, seen_wrong = request_tree(wire.wrong_rows, wire.wrong_goal)
    require(
        caller == real
        and set(wire.caller_rows) == seen
        and set(wire.wrong_rows) == seen_wrong,
        "caller did not reconstruct the receiver goal",
    )
    outer, a, (inner, b, c) = caller
    require(
        outer == inner == "pi"
        and c != ("univ", 1)
        and wrong == ("pi", a, ("pi", b, ("univ", 1))),
        "wire check did not distinguish the changed inner codomain",
    )


def controls(public, observed):
    result = capture(public, observed)
    zero = result.roots[1]
    shallow, deep = [v for v in result.variables if v.index == 0]
    lines = observed.splitlines()
    last = next(
        l
        for l in lines
        if l.startswith(f"open variable 0 {deep.position} {deep.distance} ")
    )
    fields = last.split()
    fields[5] = f"{shallow.stored[0]}:{shallow.stored[1]}"
    # A changed scope-map edge leaves the recorded cache key and result intact.
    open_line = next(
        l
        for l in reversed(lines)
        if l.startswith(f"observed-scope lookup {zero[0]} {zero[1]} ")
    )
    left, sep, active = open_line.partition(" active")
    changed_edge = left.rsplit(" ", 1)[0] + f" {zero[1] + 1}" + sep + active
    for old, new, expected in (
        (last, " ".join(fields), "variable selected the wrong physical annotation"),
        (open_line, changed_edge, "scope lookup changed an earlier edge"),
    ):
        require(old != new, "missing open return observation control")
        try:
            capture(public, observed.replace(old, new, 1))
        except ValueError as error:
            if expected != str(error):
                raise
        else:
            raise ValueError(f"accepted forged observation: {expected}")


def save(case):
    def rows(cells):
        return list(cells.items())

    def endpoint(e):
        return {
            "witness": e.witness,
            "goal": e.goal,
            "budget": e.budget,
            "rows": rows(e.rows),
            "summaries": rows(e.summaries),
            "declarations": [asdict(d) for d in e.declarations],
        }

    return {
        "roots": case.roots,
        "base": case.base,
        "entry": endpoint(case.entry),
        "exit": endpoint(case.exit),
        "events": [{**asdict(e), "table": list(e.table.items())} for e in case.events],
        "return_rows": [rows(r) for r in case.return_rows],
        "return_summaries": [rows(s) for s in case.return_summaries],
        "opens": [asdict(o) for o in case.opens],
        "variables": [
            {**asdict(v), "before": rows(v.before), "after": rows(v.after)}
            for v in case.variables
        ],
        "run": asdict(case.run),
        "wire": None
        if case.wire is None
        else {
            **asdict(case.wire),
            "caller_rows": rows(case.wire.caller_rows),
            "wrong_rows": rows(case.wire.wrong_rows),
            "caller_key": case.wire.caller_key.hex(),
            "wrong_key": case.wire.wrong_key.hex(),
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    run(args.compiler, args.out)
