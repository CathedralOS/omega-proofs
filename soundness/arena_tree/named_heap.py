"""Collect the arena, remaining budget and cache callbacks from the same successful Check."""

from pathlib import Path

from soundness.arena_tree import arena_summary as summaries, cache_journal as journal, check_journal

MARK = "named-heap "
HERE = Path(__file__).resolve().parent


def instrument_kernel(kernel, once):
    term = kernel / "term.rs"
    source = term.read_text(encoding="utf8")
    anchor = "    pub fn observe_summary_fixture(enabled: bool) {"
    source = once(source, anchor, """
    pub fn observe_named_level_flag(&self, h: TermHandle) -> Option<bool> { self.has_level_params(h) }
    pub fn named_budget(active: Option<bool>) -> bool {
        std::thread_local! { static ACTIVE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) }; }
        ACTIVE.with(|value| { if let Some(active) = active { value.set(active) }; value.get() })
    }
""" + anchor)
    term.write_text(source, encoding="utf8")
    typing = kernel / "typing.rs"
    source = typing.read_text(encoding="utf8")
    for action in ("miss", "hit", "before", "after"):
        anchor = f'inferred_types.observe_cache("{action}",'
        source = once(source, anchor,
            f'if TermArena::named_budget(None) {{ println!("named-heap state {action} {{}} {{}}", '
            'arena.len(), budget.remaining()); }\n                    ' + anchor)
    typing.write_text(source, encoding="utf8")


def mark_client(name, source, once):
    if name != "ordinary_cases.rs":
        return source
    head = "fn cached_leaf_case() {"
    source = once(source, head, (HERE / "named_heap.rs.in").read_text(encoding="utf8") +
        "\n" + head + '\n    println!("named-heap begin");\n    TermArena::observe_summary_fixture(true);')
    call = """mathematical_kernel::check_type(&mut arena, &context, named, ty, &mut Budget::default())
        .unwrap();"""
    return once(source, call, """let mut measured_budget = Budget::default();
    TermArena::observe_summary_fixture(false);
    observe_check_heap(&arena, "entry", named, ty, &measured_budget);
    TermArena::observe_summary_fixture(true);
    TermArena::named_budget(Some(true));
    mathematical_kernel::check_type(&mut arena, &context, named, ty, &mut measured_budget).unwrap();
    TermArena::named_budget(Some(false));
    TermArena::observe_summary_fixture(false);
    observe_check_heap(&arena, "exit", named, ty, &measured_budget);
    println!("named-heap end");""")


def parse_row(fields):
    tag, *xs = fields
    if tag in {"const", "var", "univ"} and len(xs) == 1:
        return tag, (summaries.u32(xs[0]),)
    if tag in {"lam", "pi", "app"} and len(xs) == 4:
        return tag, (journal.handle(":".join(xs[:2])), journal.handle(":".join(xs[2:])))
    raise ValueError("invalid ordinary constructor in named Check")


def read_capture(raw, baseline):
    require = journal.require
    lines = raw.splitlines()
    (start,) = (i for i, line in enumerate(lines) if line == MARK + "begin")
    (stop,) = (i for i, line in enumerate(lines) if line == MARK + "end")
    require(start < stop, "named Check delimiters reversed")
    cleaned, inserts, snapshots, states, reads = [], [], {}, [], []
    requested = pending_state = snapshot = None
    i = start + 1
    while i < stop:
        line = lines[i]
        i += 1
        if line.startswith(MARK + "cell "):
            _, _, slot, gen, bound, flag = line.split()
            h = journal.handle(f"{slot}:{gen}")
            physical = lines[i].split()
            i += 1
            require(physical[:4] == ["physical", "row", slot, gen], "cell has different physical row")
            require(snapshot is not None and h not in snapshot, "duplicate cell or absent snapshot")
            snapshot[h] = (parse_row(physical[4:]), summaries.optional(bound), summaries.optional(flag))
        elif line.startswith((MARK + "entry ", MARK + "exit ")):
            _, phase, size, budget, wslot, wgen, gslot, ggen = line.split()
            n = summaries.u32(size)
            require(phase not in snapshots and len(inserts) == n, "incomplete allocations at Check boundary")
            snapshot = {}
            snapshots[phase] = (n, summaries.u32(budget), journal.handle(f"{wslot}:{wgen}"),
                                journal.handle(f"{gslot}:{ggen}"), snapshot)
        elif line.startswith(MARK + "state "):
            _, _, op, count, budget = line.split()
            require(pending_state is None and summaries.u32(count) == len(inserts), "wrong cache state cursor")
            pending_state = (op, len(inserts), summaries.u32(budget))
        elif line.startswith(summaries.MARK + "request "):
            require(requested is None, "overlapping term insertion")
            requested = parse_row(line.split()[2:])
        elif line.startswith(summaries.MARK + "insert "):
            _, _, slot, gen, count, flag, cell = line.split()
            h = journal.handle(f"{slot}:{gen}")
            d, p = summaries.optional(count), summaries.optional(flag)
            actual = None if cell == "-" else tuple(map(summaries.u32, cell.split(":")))
            want = None if d is None or p is None else (h[1], d, p)
            require(requested is not None and p in (0,1,None) and actual == want, "wrong inserted tuple")
            inserts.append((h, requested, None if actual is None else d, p))
            requested = None
        elif line.startswith(summaries.MARK + "read "):
            _, _, slot, gen, count = line.split()
            reads.append((len(inserts), journal.handle(f"{slot}:{gen}"), summaries.optional(count)))
        else:
            require(not line.startswith(MARK), "unrecognized named Check event")
            if pending_state is not None:
                require(line.startswith(journal.MARK), "cache state displaced from its event")
                event = journal.event(line)
                require(pending_state[0] == event.kind, "cache state attached to wrong operation")
                states.append((*pending_state, event))
                pending_state = None
            elif line.startswith(journal.MARK) and "entry" in snapshots:
                raise ValueError("missing Check cache state")
            cleaned.append(line)
    require(requested is None and pending_state is None and list(snapshots) == ["entry","exit"], "unfinished Check")
    left, right = snapshots["entry"], snapshots["exit"]
    for n, _, _, _, cells in snapshots.values():
        require(len(cells) == n and {h:(r,d,p) for h,r,d,p in inserts[:n]} == cells,
                "raw insertions disagree with public rows or authenticated summaries")
    require(left[2:4] == right[2:4] and left[0] < right[0], "changed root or empty Check")
    plain = "\n".join(lines[:start] + cleaned + lines[stop+1:])
    # Join the stamped openings and returns to the independently validated callback roster.
    no_summary = "\n".join(l for l in plain.splitlines() if not l.startswith(summaries.MARK))
    roots, public_rows = journal.fixture_rows(baseline.splitlines(), "leafcache")
    alias, universe = roots[4], roots[0]
    (expected,) = (h for h,r in public_rows.items() if r == ("pi",(alias,universe)))
    require(public_rows[left[2]] == ("lam",(alias,alias)) and expected == left[3], "wrong public Check")
    interval = check_journal.intervals(no_summary)["lambda"]
    _, callbacks, _ = check_journal.validate("lambda",interval,alias,universe,expected)
    require([e for _,_,_,e in states] == [journal.event(l) for l in interval if l.startswith(journal.MARK)],
            "heap snapshots and public Check use different cache events")
    roots = [row for row in states if not row[3].pending]
    callbacks_with_state = []
    opened = None
    for op, pos, budget, e in roots:
        if op == "miss":
            require(opened is None, "overlapping outer inference")
            opened = (e,pos,budget)
        if op in ("hit", "after"):
            first,at,b = (e,pos,budget) if op == "hit" else opened
            callbacks_with_state.append((first,e,at,b,pos,budget))
            opened = None
    require(opened is None and [(f,l) for f,l,*_ in callbacks_with_state] == [(f,l) for f,l,_ in callbacks],
            "lost a callback state")
    queries = [tuple(journal.handle(k) for k in line.split()[2:])
               for line in interval if line.startswith(check_journal.MARK + "compare ")]
    require(all(len(q) == 3 for q in queries), "invalid comparison operands")
    return plain, inserts, reads, left, right, callbacks_with_state, states, queries


def render(inserts, reads, left, right, callbacks, states, queries):
    key, seq, row, opt = journal.lean_key, journal.lean_list, summaries.render_row, summaries.opt
    flag = {0: "(some false)", 1: "(some true)", None: "none"}

    def endpoint(e):
        n, budget, w, g, cells = e
        data = seq(f"⟨{key(h)},{row(r)},{opt(d)},{flag[p]}⟩" for h,(r,d,p) in cells.items())
        return f"⟨{n},{budget},{key(w)},{key(g)},{data}⟩"

    phase = {"miss":"miss","hit":"hit","before":"beforeStore","after":"afterStore"}
    stamps = [f"⟨.{phase[op]},{n},{b},{e.key[0]},{key(e.key[1])},"
              + (f"some {key(e.result)}" if e.result else "none") + "⟩" for op,n,b,e in states]
    xs = [f"⟨{seq(map(key,f.bindings))},{key(f.key[1])},{key(l.result)},{s},{b},{t},{c}⟩"
          for f,l,s,b,t,c in callbacks]
    goal = left[4][left[3]][0]
    text = (HERE / "NamedCheckHeap.lean.in").read_text(encoding="utf8")
    for tag, value in {
        "COMPARISONS": seq(f"({key(l)},{key(r)},{key(c)})" for l,r,c in queries),
        "WRITES": ",\n".join(f"⟨{key(h)},{row(right[4][h][0])},{flag[p]}⟩" for h,_,_,p in inserts),
        "REQUESTS": ", ".join(row(r) for _,r,_,_ in inserts),
        "STAMPS": ", ".join(stamps),
        "READS": ", ".join(f"⟨{n},{key(h)},{opt(d)}⟩" for n,h,d in reads),
        "INITIAL": endpoint(left), "FINAL": endpoint(right), "CALLS": ", ".join(xs),
        "ALIAS": key(goal[1][0]), "UNIVERSE": key(goal[1][1]),
    }.items():
        text = text.replace("@@" + tag + "@@", value)
    return text


def process(raw, baseline):
    cleaned, *capture = read_capture(raw, baseline)
    return cleaned, render(*capture)
