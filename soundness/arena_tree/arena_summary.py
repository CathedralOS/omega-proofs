"""Replay binding summaries from the physical variable-writer inference fixture."""

from pathlib import Path

from soundness.arena_tree import cache_journal

HERE = Path(__file__).resolve().parent
MARK = "arena-summary "


def instrument_term(source, once):
    methods = r"""
    pub fn observe_summary_fixture(enabled: bool) {
        SUMMARY_FIXTURE.with(|active| active.set(enabled));
    }
    pub fn observe_summary_query(&self, h: TermHandle) -> Option<u32> {
        self.required_bindings(h)
    }
"""
    source = once(source, "impl TermArena {\n    pub fn new()", """
std::thread_local! {
    static SUMMARY_FIXTURE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
impl TermArena {""" + methods + "    pub fn new()")
    begin_insert = "pub fn insert(&mut self, term: Term) -> TermHandle {"
    source = once(source, begin_insert, begin_insert + r"""
        if SUMMARY_FIXTURE.with(|active| active.get()) {
            let pair = |tag: &str, a: TermHandle, b: TermHandle| {
                println!("arena-summary request {tag} {} {} {} {}",
                    a.arena_index(), a.generation(), b.arena_index(), b.generation());
            };
            match &term {
                Term::Variable(i) => println!("arena-summary request var {i}"),
                Term::Sort(Sort::Type(Level::Constant(l))) => println!("arena-summary request univ {l}"),
                Term::Pi { domain, codomain } => pair("pi", *domain, *codomain),
                Term::Lambda { domain, body } => pair("lam", *domain, *body),
                Term::Apply { function, argument } => pair("app", *function, *argument),
                Term::Constant { declaration, levels } if levels.is_empty() =>
                    println!("arena-summary request const {declaration}"),
                _ => panic!("unexpected term in ordinary allocation fixture"),
            }
        }""")
    end_insert = "        handle\n    }\n\n    pub(super) fn required_bindings"
    source = once(source, end_insert, r"""        if SUMMARY_FIXTURE.with(|active| active.get()) {
            let value = |n: Option<u32>| n.map_or_else(|| "-".to_owned(), |x| x.to_string());
            let stored = self.binding_requirements[slot].map_or_else(|| "-".to_owned(),
                |(g, d, p)| format!("{g}:{d}:{}", u32::from(p)));
            println!("arena-summary insert {} {} {} {} {}", handle.arena_index(), handle.generation(),
                value(required), value(has_level_params.map(u32::from)), stored);
        }
""" + end_insert)
    head = "pub(super) fn required_bindings(&self, term: TermHandle) -> Option<u32> {"
    source = once(source, head, head + "\n        let actual = (|| {")
    read = "        (generation == term.generation()).then_some(required)"
    return once(source, read, read + r"""
        })();
        if SUMMARY_FIXTURE.with(|active| active.get()) {
            println!("arena-summary read {} {} {}", term.arena_index(), term.generation(),
                actual.map_or_else(|| "-".to_owned(), |x| x.to_string()));
        }
        actual""")


def mark_client(name, source, once):
    if name != "ordinary_cases.rs":
        return source
    head = "fn variable_writer_case() {"
    source = once(source, head, head + '\n    println!("arena-summary begin");\n    TermArena::observe_summary_fixture(true);')
    end = '    println!("physical roots {} {} {}", key(child), key(parent), key(domain_type));'
    return once(source, end, end + r"""
    println!("arena-summary probe");
    let stale = TermHandle::from_parts(parent.arena_index(), parent.generation() + 1);
    assert!(arena.observe_summary_query(stale).is_none());
    TermArena::observe_summary_fixture(false);
    println!("arena-summary end");""")


def u32(s):
    n = cache_journal.number(s)
    if n >= 2**32:
        raise ValueError("summary outside u32")
    return n


def optional(s):
    return None if s == "-" else u32(s)


def opt(n):
    return "none" if n is None else f"(some {n})"


def render_row(row):
    tag, args = row
    if tag in {"var", "const", "univ"} and len(args) == 1:
        name = {"var": "variable", "const": "constant", "univ": "sort"}[tag]
        return f"(.{name} {args[0]})"
    name = {"lam": "lambda", "pi": "pi", "app": "apply"}[tag]
    left, right = map(cache_journal.lean_key, args)
    return f"(.{name} {left} {right})"


def process(observed, baseline):
    require = cache_journal.require
    key = cache_journal.lean_key
    lines = observed.splitlines()
    stripped = "\n".join(line for line in lines if not line.startswith(MARK))
    (begin,) = (i for i, line in enumerate(lines) if line == MARK + "begin")
    (probe,) = (i for i, line in enumerate(lines) if line == MARK + "probe")
    (end,) = (i for i, line in enumerate(lines) if line == MARK + "end")
    require(begin < probe < end, "unordered public summary capture")
    require(not any(line.startswith(MARK) for line in lines[:begin] + lines[end+1:]), "extra summary capture")
    (parent_body, parent, _), rows = cache_journal.fixture_rows(baseline.splitlines(), "varafter")
    (_, _, domain, variable, lam), _ = cache_journal.fixture_rows(baseline.splitlines(), "varbefore")
    measured, inserted, selected = [], set(), []
    requests = []
    pending = None
    domain_cut = None
    variable_cut = None
    reading, stale = None, (parent[0], parent[1] + 1)
    for line in lines[begin+1:probe]:
        if line.startswith("cache-journal miss "):
            e = cache_journal.event(line)
            require(reading is not None and reading[0] == e.key[1], "cache miss lacks its actual summary read")
            selected.append(reading)
            if e.key[1] == domain:
                domain_cut = len(measured)
            if e.key[1] == variable:
                variable_cut = len(inserted)
        if not line.startswith(MARK):
            continue
        if line.startswith(MARK + "request "):
            _, _, tag, *args = line.split()
            require(pending is None, "allocation request before preceding return")
            if tag in ("pi", "lam", "app") and len(args) == 4:
                pending = (tag, tuple((u32(a),u32(b)) for a,b in zip(args[::2],args[1::2],strict=True)))
            elif tag in ("const", "var", "univ") and len(args) == 1:
                pending = (tag, (u32(args[0]),))
            else:
                raise ValueError("unexpected allocator request")
            requests.append(render_row(pending))
            continue
        _, op, slot, generation, *fields = line.split()
        h = cache_journal.handle(f"{slot}:{generation}")
        if op == "read":
            (bound,) = fields
            reading = (h, optional(bound))
            measured.append(f".read {key(h)} {opt(reading[1])}")
        elif op == "insert":
            count, flag, saved = fields
            d, p = optional(count), optional(flag)
            require(p in (0, 1, None) and h in rows and h not in inserted, "unexpected Rust insertion")
            require(pending == rows[h], "requested row differs from the independently read returned row")
            pending = None
            inserted.add(h)
            record = None if saved == "-" else tuple(map(u32, saved.split(":")))
            wanted = None if d is None or p is None else (h[1], d, p)
            require(record == wanted, "stored tuple disagrees with returned handle or constructor folds")
            flag_term = {0: "(some false)", 1: "(some true)", None: "none"}[p]
            measured.append(f".insert ⟨{key(h)},{render_row(rows[h])},{flag_term}⟩ {opt(d)} {opt(None if record is None else record[1])}")
        else:
            raise ValueError("unknown summary event")
    require(pending is None and len(requests) == len(inserted), "missing allocation return")
    require(inserted == rows.keys(), "public final rows differ from the measured insertions")
    require(selected == [(lam, 1), (domain, 0), (variable, 2)], "wrong physical reads at cache misses")
    require(lines[probe+1:end] == [f"{MARK}read {stale[0]} {stale[1]} -"], "stale generation did not miss")
    template = (HERE / "SummaryTraceExample.lean.in").read_text(encoding="utf8")
    tag, (shifted_domain, shifted_body) = rows[parent_body]
    require(tag == "pi", "shifted variable type is not a Pi")
    for tag, value in {
        "EVENTS": ",\n  ".join(measured),
        "REQUESTS": ", ".join(requests),
        "PARENT": key(parent),
        "PARENT_BODY": key(parent_body),
        "INPUT_VAR": key(variable),
        "VAR_CUT": str(variable_cut),
        "SHIFTED_DOMAIN": key(shifted_domain),
        "SHIFTED_BODY": key(shifted_body),
        "DOMAIN": key(domain),
        "DOMAIN_CUT": str(domain_cut),
        "STALE": key(stale),
    }.items():
        template = template.replace("@@" + tag + "@@", value)
    return stripped, template
