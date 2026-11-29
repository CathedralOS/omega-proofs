"""Observe the two public named checks on the optimized Rust scheduler in a scratch package."""

import argparse
import itertools
import json
import shutil
import subprocess
import tempfile
import tomllib
from dataclasses import asdict, dataclass
from pathlib import Path

import verify
from soundness.arena_tree import (
    cache_journal,
    check_journal,
    named_check_grant,
    named_heap,
    scheduler_observer,
)
from soundness.arena_tree import scope_observer as scope
from soundness.ground.driver import matching

REVISION = "cb249322cc95d22f5fe97c40732eda6cf3042f7b"
RESTORED = "eb0407873f41765f4691feda22b701634b0f685d"
KERNEL_TREE = "9a0c8407a7c2556922c93dfea067fbd357a4b09a"
BEFORE_RESTORE = "af290ab696d6833b40938e989ea859a7924296aa"
BEFORE_RESTORE_TREE = "47204e188fb5a6c9a7a16d6b115694a9a0a97315"
HERE = Path(__file__).resolve().parent
require = cache_journal.require
once = scope.replace_once
Key = tuple[int, int]


@dataclass(frozen=True)
class Declaration:
    ordinal: int
    ordinary: bool
    arity: int
    type: Key
    body: Key | None


@dataclass(frozen=True)
class Endpoint:
    witness: Key
    goal: Key
    budget: int
    rows: dict[Key, tuple[str, tuple]]
    summaries: dict[Key, tuple[int | None, bool | None]]
    declarations: tuple[Declaration, ...]


@dataclass(frozen=True)
class Comparison:
    tick: int
    route: str
    left: Key
    right: Key
    carrier: Key


@dataclass(frozen=True)
class Case:
    run: scheduler_observer.Run
    entry: Endpoint
    exit: Endpoint
    events: tuple[cache_journal.Event, ...]
    comparisons: tuple[Comparison, ...]
    positions: tuple[tuple[int, int], ...]
    return_rows: tuple[dict[Key, tuple[str, tuple]], ...]

    @property
    def declarations(self):
        return self.entry.declarations


@dataclass(frozen=True)
class Grant:
    witness: Key
    goal: Key
    granted: tuple[int, ...]
    used: tuple[int, ...]
    missing: tuple[int, ...]


@dataclass(frozen=True)
class Capture:
    cases: dict[str, Case]
    grant: Grant | None

    @property
    def runs(self):
        return {name: case.run for name, case in self.cases.items()}


def instrument(source, *, carrier_first=False):
    # Keep the observer's spelling of every physical frame and closure query.
    source = scheduler_observer.instrument(source, once)
    hook = (HERE / "cache_journal.rs.in").read_text(encoding="utf8")
    start = hook.index("            let mut entries:")
    stop = hook.index('            println!("{line}");', start)
    if not carrier_first:
        hook = (
            hook[:start]
            + """            let mut entries: Vec<_> = self.types.iter()
                .map(|(&(id,h),&ty)| (id.0,h.arena_index(),h.generation(),ty)).collect();
            for (slot,cell) in self.scope_zero.iter().enumerate() {
                if let Some((generation,ty)) = cell { entries.push((0,slot.try_into().unwrap(),*generation,*ty)); }
            }
            entries.sort_unstable_by_key(|&(scope,slot,generation,_)| (scope,slot,generation));
            for (id,slot,generation,ty) in entries { write!(line, " {id}:{slot}:{generation}={}",key(ty)).unwrap(); }
"""
            + hook[stop:]
        )
    hook = once(hook, "&self, event: &str", "&self, arena: &TermArena, event: &str")
    hook = once(
        hook,
        'println!("{line}");',
        """println!("{line}");
            if matches!(event,"hit" | "after") {
                println!("current return {event} {} {} {} {}",scope.0,key(term),key(result.unwrap()),arena.len());
                arena.observed_current_dump_rows();
                println!("current return-end");
            }""",
    )
    under = "        fn under(context: &Context) -> Self {"
    source = once(
        source,
        under,
        hook
        + (HERE / "scope_observer.rs.in").read_text(encoding="utf8")
        + under
        + "\n            if scheduler_enabled() {Self::observe_scope(context,None);}",
    )
    opened = "                    inferred_types.scope(&context)\n"
    source = once(
        source,
        opened,
        """                    let id=inferred_types.scope(&context);
                    if scheduler_enabled() { InferredTypes::observe_scope(&context,Some((inferred_types,term,id))); }
                    id
""",
    )

    def stamp(kind, ty):
        return f'if scheduler_enabled() {{ println!("current state {kind} {{}} {{}}",arena.len(),budget.remaining()); inferred_types.observe_cache(arena,"{kind}",&context,&pending,scope,term,{ty}); }}'

    hit = "if let Some(ty) = inferred_types.get(scope, term) {"
    miss = "pending.push(Pending::RememberInference { scope, term });"
    store = "inferred_types.insert(scope, term, ty);"
    if carrier_first:
        hit = "if let Some(&ty) = inferred_types.types.get(&(scope, term)) {"
        store = "inferred_types.types.insert((scope, term), ty);"
    source = once(
        source, hit, hit + "\n                    " + stamp("hit", "Some(ty)")
    )
    source = once(source, miss, stamp("miss", "None") + "\n                    " + miss)
    source = once(
        source,
        store,
        "\n                        ".join(
            (stamp("before", "Some(ty)"), store, stamp("after", "Some(ty)"))
        ),
    )
    same = """if query.terms.left == query.terms.right {
                        JudgmentValue::Converted(true)
                    } else {"""
    if carrier_first:
        route = "                Operation::Convert(query) => {"
        return once(
            source,
            route,
            route
            + '\n                    if scheduler_enabled() {println!("current compare delegated {}",scheduler_query(&query));}',
        )
    return once(
        source,
        same,
        same.replace(
            "JudgmentValue::Converted(true)",
            'if scheduler_enabled() {println!("current compare identical {}",scheduler_query(&query));}\n'
            "                        JudgmentValue::Converted(true)",
        )
        + '\n                        if scheduler_enabled() {println!("current compare delegated {}",scheduler_query(&query));}',
    )


def client(original, observed):
    start = original.index("fn main() {")
    source = (
        "#![allow(dead_code,unused_imports)]\n"
        + original[:start]
        + "fn main() { cached_leaf_case(); }"
        + original[matching(original, original.index("{", start)) :]
    )
    if not observed:
        return source
    source = check_journal.mark_client(scope.SOURCE, source, once)
    source = scheduler_observer.mark_client(scope.SOURCE, source, once)
    source = once(
        source,
        "fn cached_leaf_case()",
        (HERE / "current_heap.rs.in").read_text(encoding="utf8")
        + "\nfn cached_leaf_case()",
    )
    for name, witness in (("lambda", "named"), ("wrong", "alias")):
        begin = f'println!("check-journal begin {name}");'
        end = f'println!("check-journal end {name}");'
        left = source.index(begin)
        right = source.index(end, left) + len(end)
        body = source[left:right]
        body = once(body, "&mut Budget::default()", "&mut measured")
        body = once(
            body,
            begin,
            begin
            + f'\n    let mut measured=Budget::default();\n    current_dump(&arena,&context,"entry",{witness},ty,&measured);',
        )
        body = once(
            body,
            end,
            f'current_dump(&arena,&context,"exit",{witness},ty,&measured);\n    ' + end,
        )
        source = source[:left] + body + source[right:]
    return source


def scratch_kernel(compiler, directory, *, carrier_first):
    original = compiler / scope.KERNEL
    dest = directory / "kernel"
    shutil.copytree(original, dest)
    typing = dest / "typing.rs"
    typing.write_text(
        instrument(typing.read_text(encoding="utf8"), carrier_first=carrier_first),
        encoding="utf8",
    )
    term = dest / "term.rs"
    text = term.read_text(encoding="utf8")
    anchor = "    pub fn get(&self, handle: TermHandle) -> Term {"
    # Use the same public row encoding and the same live iterator at the
    # call boundary and inside each Rust hit/after-store event.
    fixture = (HERE / scope.SOURCE).read_text(encoding="utf8")
    helpers = [(HERE / "ordinary_row.rs").read_text(encoding="utf8")]
    for name in ("key", "row"):
        start = fixture.index("fn " + name + "(")
        helpers.append(fixture[start : matching(fixture, fixture.index("{", start))])
    rows = (HERE / "current_rows.rs.in").read_text(encoding="utf8")
    rows = once(rows, "@@ROW_HELPERS@@", "\n".join(helpers))
    term.write_text(once(text, anchor, rows + "\n" + anchor), encoding="utf8")
    manifest = dest / "Cargo.toml"
    text = manifest.read_text(encoding="utf8")
    for dep in tomllib.loads(text)["dependencies"].values():
        path = dep["path"]
        text = once(
            text,
            f'path = "{path}"',
            f'path = "{(original / path).resolve().as_posix()}"',
        )
    workspace = tomllib.loads((compiler / "Cargo.toml").read_text(encoding="utf8"))[
        "workspace"
    ]["package"]
    text += "\n[workspace]\n[workspace.package]\n" + "".join(
        f"{k}={json.dumps(workspace[k])}\n" for k in ("edition", "license", "version")
    )
    manifest.write_text(text, encoding="utf8")
    return dest


def declaration(ordinal, line):
    prefix, tag, ordinary, arity, slot, generation, *rest = line.split()
    require(
        (prefix, tag) == ("physical", "declaration")
        and ordinary in {"0", "1"}
        and (rest == ["-"] or len(rest) == 2),
        "invalid checked declaration",
    )
    (ty,) = scope.keys([slot, generation])
    body = None if rest == ["-"] else scope.keys(rest)[0]
    return Declaration(ordinal, ordinary == "1", cache_journal.number(arity), ty, body)


def read_cells(lines, at, count):
    rows, summaries = {}, {}
    for _ in range(count):
        pre, kind, slot, gen, required, flag = lines[at].split()
        (h,) = scope.keys([slot, gen])
        physical, row, s, g, *fields = lines[at + 1].split()
        require(
            (pre, kind, physical, row, s, g)
            == ("current", "cell", "physical", "row", slot, gen)
            and h not in rows
            and flag in ("0", "1", "-"),
            "invalid or repeated arena cell",
        )
        rows[h] = named_heap.parse_row(fields)
        summaries[h] = (
            None if required == "-" else cache_journal.number(required),
            None if flag == "-" else flag == "1",
        )
        at += 2
    return rows, summaries, at


def read_return(lines, i):
    prefix, tag, kind, scope_id, term, result, count = lines[i].split()
    require(
        (prefix, tag) == ("current", "return") and kind in ("hit", "after"),
        "invalid cache return heap header",
    )
    q = (cache_journal.number(scope_id), cache_journal.handle(term))
    k = cache_journal.handle(result)
    rows, metadata, stop = read_cells(lines, i + 1, cache_journal.number(count))
    require(lines[stop] == "current return-end", "incomplete cache return heap")
    require(k in rows, "returned handle absent from cache-time heap")
    return (kind, q, k), rows, metadata, stop + 1


def read_dump(lines, i):
    head = lines[i].split()
    require(len(head) == 9, "invalid physical heap header")
    phase = head[2]
    witness, goal = scope.keys(head[3:7])
    budget, count = map(cache_journal.number, head[7:])
    at = i + 1
    rows, summaries, at = read_cells(lines, at, count)
    prefix, tag, count = lines[at].split()
    require(
        (prefix, tag) == ("current", "declarations"), "missing checked declaration rows"
    )
    ds = []
    for ordinal in range(cache_journal.number(count)):
        at += 1
        ds.append(declaration(ordinal, lines[at]))
    require(lines[at + 1] == "current done", "incomplete arena dump")
    return phase, Endpoint(witness, goal, budget, rows, summaries, tuple(ds)), at + 2


def capture(baseline, observed, grant_output=None, *, carrier_first=False):
    intervals = check_journal.intervals(observed)
    runs = scheduler_observer.capture(observed, baseline)
    roots, public_rows = cache_journal.fixture_rows(baseline.splitlines(), "leafcache")
    recorded_declarations = tuple(
        declaration(i, line)
        for i, line in enumerate(
            line
            for line in baseline.splitlines()
            if line.startswith("physical declaration ")
        )
    )
    cases = {}
    plain = []
    lines = observed.splitlines()
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("current dump "):
            _, _, i = read_dump(lines, i)
            continue
        if line.startswith("current return "):
            _, _, _, i = read_return(lines, i)
            continue
        if not line.startswith(
            (
                "current compare ",
                "current state ",
                scheduler_observer.MARK,
                scope.MARK,
                check_journal.MARK,
                cache_journal.MARK,
                "mbx[",
            )
        ):
            plain.append(line)
        i += 1
    require(
        plain
        == [line for line in baseline.splitlines() if not line.startswith("mbx[")],
        "observer changed the public result",
    )
    for name, segment in intervals.items():
        run = runs[name]
        endpoints, comp, positions = {}, [], []
        returned, metas = [], []
        events = tuple(
            cache_journal.event(line)
            for line in segment
            if line.startswith(cache_journal.MARK)
        )
        physical = [
            line
            for line in segment
            if line.startswith((scope.MARK, cache_journal.MARK))
        ]
        cache_journal.replay_forest(physical)
        i, tick = 0, -1
        while i < len(segment):
            line = segment[i]
            if line.startswith("current dump "):
                phase, endpoint, i = read_dump(segment, i)
                require(phase not in endpoints, "repeated heap endpoint")
                endpoints[phase] = endpoint
                continue
            if line.startswith("current return "):
                require(
                    i > 0 and segment[i - 1].startswith(cache_journal.MARK),
                    "cache-time heap did not follow return",
                )
                event = cache_journal.event(segment[i - 1])
                stamp, rows, metadata, i = read_return(segment, i)
                require(
                    stamp == (event.kind, event.key, event.result),
                    "cache-time heap describes a different return",
                )
                require(
                    len(rows) == positions[-1][0],
                    "cache-time heap disagrees with measured arena length",
                )
                returned.append(rows)
                metas.append(metadata)
                continue
            if line.startswith("scheduler tick "):
                tick += 1
            elif line.startswith("current state "):
                _, _, kind, cells, budget = line.split()
                require(
                    segment[i + 1].startswith(cache_journal.MARK + kind + " "),
                    "unmatched physical cache position",
                )
                positions.append(
                    (cache_journal.number(cells), cache_journal.number(budget))
                )
            elif line.startswith("current compare "):
                _, _, path, l, r, c = line.split()
                before, after = run.snapshots[tick : tick + 2]
                require(
                    before.point == scheduler_observer.Atom("Convert", (l, r, c)),
                    "conversion reads different operands",
                )
                if path == "identical":
                    require(
                        not carrier_first
                        and l == r
                        and after.point
                        == scheduler_observer.Atom("converted", ("true",))
                        and before.frames == after.frames
                        and before.bindings == after.bindings,
                        "identical-handle conversion did not return directly",
                    )
                else:
                    require(
                        path == "delegated"
                        and (carrier_first or l != r)
                        and after.point == scheduler_observer.Atom("Infer", (c,))
                        and after.frames[2:] == before.frames
                        and before.bindings == after.bindings
                        and after.frames[0]
                        == scheduler_observer.Atom(
                            "Conversion", ("SharedSort", l, r, c)
                        )
                        and after.frames[1]
                        == scheduler_observer.Atom(
                            "ConversionScope", (), len(before.bindings)
                        ),
                        "delegated conversion did not request the observed carrier",
                    )
                comp.append(
                    Comparison(tick, path, *map(cache_journal.handle, (l, r, c)))
                )
            i += 1
        require(
            [c.tick for c in comp]
            == [i for i, s in enumerate(run.snapshots) if s.point.tag == "Convert"],
            "missing conversion branch",
        )
        require(
            list(endpoints) == ["entry", "exit"], "missing or reordered heap endpoints"
        )
        entry, exit = endpoints.values()
        question = tuple(map(cache_journal.handle, run.snapshots[0].point.args))
        require(
            (entry.witness, entry.goal) == question == (exit.witness, exit.goal)
            and entry.declarations == exit.declarations == recorded_declarations
            and all(exit.rows.get(h) == r for h, r in entry.rows.items())
            and all(exit.summaries.get(h) == r for h, r in entry.summaries.items()),
            "changed Check roots, declarations or prior rows",
        )
        require(
            all(
                e.key[1] in exit.rows and (e.result is None or e.result in exit.rows)
                for e in events
            )
            and all(
                h in entry.rows
                for d in entry.declarations
                for h in (d.type, d.body)
                if h is not None
            ),
            "measured return or declaration has no physical row",
        )
        require(
            all(exit.rows.get(h) == r for h, r in public_rows.items())
            and all(h in entry.rows for h in roots),
            "endpoint differs from untouched public constructors",
        )
        require(
            len(positions) == len(events)
            and all(
                len(entry.rows) <= n <= len(exit.rows)
                and exit.budget <= b <= entry.budget
                for n, b in positions
            ),
            "invalid cache heap or budget",
        )
        require(
            all(a <= b and p >= q for (a, p), (b, q) in itertools.pairwise(positions)),
            "cache positions went backwards",
        )
        for event, (count, _) in zip(events, positions, strict=True):
            live = set(list(exit.rows)[:count])
            require(
                event.key[1] in live
                and (event.result is None or event.result in live)
                and all(
                    key[1] in live and value in live
                    for key, value in event.table.items()
                ),
                "cache read precedes its physical allocation",
            )
        require(
            len(returned) == sum(e.kind in {"hit", "after"} for e in events),
            "missing physical cache return heap",
        )
        for seq in (
            [entry.rows, *returned, exit.rows],
            [entry.summaries, *metas, exit.summaries],
        ):
            for old, new in itertools.pairwise(seq):
                require(
                    all(k in new and new[k] == v for k, v in old.items()),
                    "cache-time row or summary changed before the next snapshot",
                )
        cases[name] = Case(
            run, entry, exit, events, tuple(comp), tuple(positions), tuple(returned)
        )
    grant = None
    if grant_output is not None:
        named_check_grant.render(grant_output, baseline)
        (line,) = (
            l for l in grant_output.splitlines() if l.startswith(named_check_grant.MARK)
        )
        fields = line.split()
        witness, goal = scope.keys(fields[2:6])
        granted, used, missing = (
            tuple(map(cache_journal.number, s.split(","))) for s in fields[7::2]
        )
        entry = cases["lambda"].entry
        require(
            (witness, goal) == (entry.witness, entry.goal),
            "grant evidence names different scheduler handles",
        )
        grant = Grant(witness, goal, granted, used, missing)
    return Capture(cases, grant)


def controls(baseline, observed, *, carrier_first=False):
    scheduler_observer.controls(observed, baseline)
    branches = [
        line for line in observed.splitlines() if line.startswith("current compare ")
    ]
    delegated = next(
        line for line in branches if line.startswith("current compare delegated ")
    )
    stored = next(
        line
        for line in observed.splitlines()
        if line.startswith("cache-journal after ")
    )
    # Corrupt the result's own row in just one physical return snapshot. The
    # declaration, cache table, handle and all later Rust dumps stay intact.
    lines = observed.splitlines()
    previous = None
    for index, line in enumerate(lines):
        if not line.startswith("current return "):
            continue
        (_, _, k), rows, _, stop = read_return(lines, index)
        if previous is not None and k not in previous and rows[k][0] == "univ":
            break
        previous = rows
    else:
        raise ValueError("no freshly allocated universe return for row controls")
    block = lines[index:stop]
    slot, generation = k
    target = next(
        i
        for i, cell in enumerate(block)
        if cell.startswith(f"current cell {slot} {generation} ")
    )
    changed_row = block.copy()
    changed_row[target + 1] = (
        f"physical row {slot} {generation} univ {rows[k][1][0] + 1}"
    )
    missing = block.copy()
    missing[0] = missing[0].rsplit(" ", 1)[0] + f" {len(rows) - 1}"
    del missing[target : target + 2]
    original_block = "\n".join(block)
    altered = (
        (
            original_block,
            "\n".join(changed_row),
            "cache-time row or summary changed before the next snapshot",
        ),
        (
            original_block,
            "\n".join(missing),
            "returned handle absent from cache-time heap",
        ),
        (
            delegated,
            delegated.replace(" delegated ", " identical "),
            "identical-handle conversion did not return directly",
        ),
        (stored, stored.rsplit(" |", 1)[0] + " |", "wrong post-insertion table"),
    )
    if not carrier_first:
        direct = next(
            line for line in branches if line.startswith("current compare identical ")
        )
        altered += (
            (
                direct,
                direct.replace(" identical ", " delegated "),
                "delegated conversion did not request the observed carrier",
            ),
        )
    else:
        require(
            all(line.startswith("current compare delegated ") for line in branches),
            "unexpected fast comparison before the restore",
        )
    for original, changed, expected in altered:
        try:
            capture(
                baseline,
                observed.replace(original, changed, 1),
                carrier_first=carrier_first,
            )
        except ValueError as error:
            if str(error) != expected:
                raise
        else:
            raise ValueError(f"observer accepted altered evidence: {expected}")


def save(report):
    def endpoint(e):
        return {
            "witness": e.witness,
            "goal": e.goal,
            "budget": e.budget,
            "cells": [[key, row, *e.summaries[key]] for key, row in e.rows.items()],
            "declarations": [asdict(d) for d in e.declarations],
        }

    def event(e):
        return {**asdict(e), "table": [[key, v] for key, v in sorted(e.table.items())]}

    return {
        name: {
            "run": asdict(c.run),
            "entry": endpoint(c.entry),
            "exit": endpoint(c.exit),
            "events": [event(e) for e in c.events],
            "positions": c.positions,
            "return_rows": [list(rows.items()) for rows in c.return_rows],
            "comparisons": [asdict(b) for b in c.comparisons],
        }
        for name, c in report.cases.items()
    }


def run(compiler, out, *, carrier_first=False):
    compiler, out = Path(compiler).resolve(), Path(out).resolve()
    revision, kernel_tree = subprocess.check_output(
        ["git", "-C", compiler, "rev-parse", "HEAD", f"HEAD:{scope.KERNEL.as_posix()}"],
        text=True,
    ).splitlines()
    require(
        (revision, kernel_tree) == (BEFORE_RESTORE, BEFORE_RESTORE_TREE)
        if carrier_first
        else revision in (REVISION, RESTORED) and kernel_tree == KERNEL_TREE,
        "unexpected kernel revision or tree for the selected comparison path",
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
        ],
        check=True,
    )
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as temp:
        work = Path(temp)
        original = (HERE / scope.SOURCE).read_text(encoding="utf8")
        logs = []
        for name, kernel in (
            ("public", compiler / scope.KERNEL),
            ("observed", scratch_kernel(compiler, work, carrier_first=carrier_first)),
            ("grant", compiler / scope.KERNEL),
        ):
            pkg = work / name
            pkg.mkdir()
            for f in scope.COMPANIONS:
                shutil.copyfile(HERE / f, pkg / f)
            source = client(original, name == "observed")
            if name == "grant":
                call = """mathematical_kernel::check_type(&mut arena, &context, named, ty, &mut Budget::default())
        .unwrap();"""
                source = once(
                    source,
                    call,
                    call
                    + "\n    "
                    + (HERE / "named_check_grant.rs.in").read_text(encoding="utf8"),
                )
            (pkg / scope.SOURCE).write_text(source, encoding="utf8")
            dependencies = {
                "arena": compiler / "source-rust/foundation/arena",
                "mathematical-kernel": kernel,
            }
            if name == "grant":
                compiler_crates = compiler / "source-rust/subsystems/compiler"
                dependencies.update(
                    {
                        "terminal-wire": compiler_crates / "psi/artifact/wire",
                        "semantic-vocabulary": compiler_crates
                        / "foundation/semantic-records",
                    }
                )
            manifest = '[package]\nname="arena-tree-check"\nversion="0.1.0"\nedition="2024"\n[dependencies]\n'
            manifest += "".join(
                f'{k}={{path="{v.as_posix()}"}}\n' for k, v in dependencies.items()
            )
            manifest += f'[[example]]\nname="trees"\npath="{scope.SOURCE}"\n'
            (pkg / "Cargo.toml").write_text(manifest, encoding="utf8")
            log = verify.run(
                [
                    "mbx",
                    "run",
                    "--offline",
                    "--quiet",
                    "--manifest-path",
                    pkg / "Cargo.toml",
                    "--target-dir",
                    HERE.parents[1] / "receiver/target",
                    "--example",
                    "trees",
                ],
                cwd=compiler,
            )
            (out / (name + ".log")).write_text(log, encoding="utf8")
            logs.append(log)
    report = capture(*logs, carrier_first=carrier_first)
    controls(*logs[:2], carrier_first=carrier_first)
    (out / "grant.json").write_text(
        json.dumps(asdict(report.grant), indent=2) + "\n", encoding="utf8"
    )
    (out / "capture.json").write_text(
        json.dumps(save(report), indent=2) + "\n", encoding="utf8"
    )
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compiler", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument(
        "--before-restore",
        action="store_true",
        help="Replay the reviewed carrier-first revision",
    )
    args = p.parse_args()
    run(args.compiler, args.out, carrier_first=args.before_restore)
