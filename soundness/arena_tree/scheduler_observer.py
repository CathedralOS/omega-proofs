"""Read the live pending stack at both program points of drive_in_context."""

from dataclasses import dataclass, replace
from pathlib import Path

from soundness.arena_tree import cache_journal as journal, check_journal
from soundness.driver_flow.scopes import SAVED

HERE = Path(__file__).resolve().parent
MARK = "scheduler "


def instrument(source, once):
    site = "    fn drive_in_context<'a>("
    source = once(source, site, (HERE / "scheduler_observer.rs.in").read_text(encoding="utf8") + "\n\n" + site)
    op = "        let mut current = operation;\n        loop {"
    source = once(source, op, op + """
            if scheduler_enabled() { scheduler_tick(scheduler_op(&current), &pending, &context); }""")
    delivered = "            loop {\n                match pending.pop() {"
    source = once(source, delivered, """            loop {
                if scheduler_enabled() { scheduler_tick(scheduler_value(&value), &pending, &context); }
                match pending.pop() {""")
    bound = "let scope = if arena.required_bindings(term) == Some(0) {"
    source = once(source, bound, """let closed = arena.required_bindings(term) == Some(0);
                if scheduler_enabled() { println!("scheduler closed {closed}"); }
                let scope = if closed {""")
    call = "    judgments::check(arena, context, term, expected, budget)\n}"
    return once(source, call, """    let result = judgments::check(arena, context, term, expected, budget);
    judgments::scheduler_outcome(&result);
    result
}""")


def mark_client(name, source, once):
    if name != "ordinary_cases.rs":
        return source
    for case in ("lambda","wrong"):
        begin = f'println!("check-journal begin {case}");'
        end = f'println!("check-journal end {case}");'
        source = once(source, begin, begin + "\n    TermArena::observe_scheduler(true);")
        source = once(source, end, "TermArena::observe_scheduler(false);\n    " + end)
    return source


@dataclass(frozen=True)
class Atom:
    tag: str
    args: tuple
    prefix: int | None = None


@dataclass(frozen=True)
class Snapshot:
    point: Atom
    frames: tuple
    bindings: tuple
    closed: bool | None = None
    scope: int | None = None


@dataclass(frozen=True)
class Run:
    snapshots: tuple
    outcome: Atom


def stripped(text):
    return "\n".join(line for line in text.splitlines() if not line.startswith(MARK))


def atom(text):
    tag, *args = text.split()
    prefix = None
    if args and args[-1].startswith("prefix="):
        prefix = journal.number(args.pop().removeprefix("prefix="))
    return Atom(tag,tuple(args),prefix)


def capture(raw, baseline):
    """Pair each raw Infer with the actual lookup without recomputing its cache key."""
    roots, rows = journal.fixture_rows(baseline.splitlines(), "leafcache")
    u, alias = roots[0],roots[4]
    w, = (h for h,r in rows.items() if r == ("lam",(alias,alias)))
    e, = (h for h,r in rows.items() if r == ("pi",(alias,u)))
    result = {}
    measured = check_journal.intervals(raw)
    show = lambda h: f"{h[0]}:{h[1]}"
    for name, lines in measured.items():
        want = Atom("Check",(show(w if name == "lambda" else alias),show(e)))
        answer = Atom("checked",()) if name == "lambda" else Atom("TypeMismatch",(show(e),show(u)))
        result[name] = session(lines, want, answer)
    count = sum(line.startswith(MARK) for lines in measured.values() for line in lines)
    journal.require(count == sum(line.startswith(MARK) for line in raw.splitlines()), "scheduler observation outside measured checks")
    return result


def session(lines, want, answer):
    """Read one public check from physical operation, resume and cache lookup observations."""
    show = lambda h: f"{h[0]}:{h[1]}"
    ticks, lookups, out, closed = [], {}, None, None
    for line in lines:
        if line.startswith(MARK + "tick "):
            journal.require(out is None, "scheduler continued past its public outcome")
            if ticks and ticks[-1].point.tag == "Infer":
                journal.require(ticks[-1].scope is not None, "Infer lost its physical cache lookup")
            p,fs,bs = line.removeprefix(MARK+"tick ").split(" | ")
            frames = tuple(map(atom,fs.split(";"))) if fs else ()
            journal.require(all((f.tag in SAVED) == (f.prefix is not None) for f in frames),
                            "frame lost or gained a saved prefix")
            ticks.append(Snapshot(atom(p),frames,tuple(map(journal.handle,bs.split()))))
        elif line.startswith(MARK + "closed "):
            b = line.removeprefix(MARK+"closed ")
            journal.require(b in {"true","false"} and closed is None and ticks and ticks[-1].point.tag == "Infer",
                            "unexpected closure query")
            closed = b == "true"
        elif line.startswith((journal.MARK+"miss ",journal.MARK+"hit ")):
            ev = journal.event(line)
            journal.require(ticks and ticks[-1].point == Atom("Infer",(f"{ev.key[1][0]}:{ev.key[1][1]}",)) and
                            ticks[-1].bindings == ev.bindings and closed is not None and ticks[-1].scope is None,
                            "scheduler Infer disagrees with the independent cache journal")
            ticks[-1] = replace(ticks[-1], closed=closed,scope=ev.key[0])
            memo = tuple((journal.number(f.args[0]),journal.handle(f.args[1])) for f in reversed(ticks[-1].frames)
                         if f.tag == "RememberInference")
            journal.require(memo == ev.pending, "scheduler memo frames disagree with the independent cache journal")
            lookups[len(ticks)-1] = ev
            closed = None
        elif line.startswith(MARK+"return "):
            journal.require(out is None, "repeated scheduler return")
            out = atom(line.removeprefix(MARK+"return "))
        else:
            journal.require(not line.startswith(MARK), "unknown scheduler observation")
    journal.require(ticks and ticks[0] == Snapshot(want,(),()) and out == answer and closed is None,
                    "wrong public scheduler inputs or outcome")
    if answer == Atom("checked",()):
        journal.require(ticks[-1] == Snapshot(Atom("checked",()),(),()), "missing final checked return")
    else:
        last = ticks[-1]
        journal.require(last.point == Atom("converted",("false",)) and last.frames and
                        last.frames[0] == Atom("Compared.Check",answer.args),
                        "public mismatch bypassed the observed check comparison")
    for i, ev in lookups.items():
        before, after = ticks[i:i+2]
        if ev.kind == "hit":
            journal.require(after.point == Atom("inferred",(show(ev.result),)) and
                            after.frames == before.frames, "cache hit did not deliver its stored handle")
        else:
            pushed = len(after.frames) - len(before.frames)
            memo = Atom("RememberInference",(str(ev.key[0]),show(ev.key[1])))
            journal.require(pushed > 0 and after.frames[pushed-1:] == (memo,*before.frames),
                            "fresh infer did not install its observed memo frame")
    return Run(tuple(ticks),out)


def controls(raw, baseline):
    # Removing the immediate miss delivery skips directly to its parent. Altering
    # a cache hit's result preserves the operation tags, frame stack and binders.
    runs = check_journal.intervals(raw)
    for shape, expected in (
        ("miss", "fresh infer did not install its observed memo frame"),
        ("hit", "cache hit did not deliver its stored handle"),
    ):
        rows = runs["lambda"]
        prior = None
        for at, line in enumerate(rows):
            if line.startswith(journal.MARK):
                prior = journal.event(line)
            elif line.startswith(MARK+"tick "):
                if prior is not None and prior.kind == shape and line.startswith(MARK+"tick inferred "):
                    altered = rows.copy()
                    if shape == "miss":
                        del altered[at]
                    else:
                        prefix, tail = line.split(" | ",1)
                        altered[at] = prefix.rsplit(" ",1)[0] + " 4294967295:1 | " + tail
                    break
                prior = None
        else:
            raise ValueError(f"scheduler control did not find a {shape} delivery")
        start, stop = "check-journal begin lambda\n", "\ncheck-journal end lambda"
        head, interval = raw.split(start)
        _, rest = interval.split(stop,1)
        changed = head + start + "\n".join(altered) + stop + rest
        try:
            capture(changed, baseline)
        except ValueError as error:
            if str(error) != expected:
                raise
        else:
            raise ValueError(f"accepted altered {shape} delivery")
