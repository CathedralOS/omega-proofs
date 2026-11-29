"""Check the lookup, suspension and write sequence of three public inference calls."""

from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
MARK = "cache-journal "


def instrument(text, once):
    declaration = "        fn under(context: &Context) -> Self {"
    text = once(
        text, declaration, (HERE / "cache_journal.rs.in").read_text(encoding="utf8") + "\n" + declaration
    )
    hit = "if let Some(&ty) = inferred_types.types.get(&(scope, term)) {"
    miss = "pending.push(Pending::RememberInference { scope, term });"
    store = "inferred_types.types.insert((scope, term), ty);"

    def event(kind, result):
        return f'inferred_types.observe_cache("{kind}", &context, &pending, scope, term, {result});'

    text = once(text, hit, hit + "\n                    " + event("hit", "Some(ty)"))
    text = once(text, miss, event("miss", "None") + "\n                    " + miss)
    return once(
        text,
        store,
        "\n                        ".join((event("before", "Some(ty)"), store, event("after", "Some(ty)"))),
    )


def mark_client(name, source, once):
    points = {
        "ordinary_cases.rs": [
            (
                "variable",
                "let parent = infer_type(&mut arena, &context, lambda, &mut Budget::default()).unwrap();",
            ),
            ("shared", "let (shared, inferred, successor) = infer_lambda(u, u, &Context::empty(), 2);"),
        ],
        "inference_tree.rs": [
            (
                "application",
                "let actual = infer_type(&mut arena, &ctx, lam, &mut Budget::default()).unwrap();",
            ),
        ],
    }
    for label, call in points.get(name, []):
        source = once(
            source,
            call,
            f'println!("cache-journal begin {label}");\n    {call}\n    println!("cache-journal end {label}");',
        )
    return source


@dataclass(frozen=True)
class Event:
    kind: str
    key: tuple
    result: tuple | None
    bindings: tuple
    pending: tuple
    carrier: tuple | None
    table: dict


@dataclass(frozen=True)
class Call:
    kind: str
    key: tuple
    bindings: tuple
    result: tuple
    carrier: tuple | None
    children: tuple


def number(token):
    if not token.isascii() or not token.isdecimal():
        raise ValueError(f"invalid unsigned integer {token!r}")
    return int(token)


def handle(text):
    slot, generation = map(number, text.split(":"))
    if not (0 < slot < 2**32 and 0 < generation < 2**32):
        raise ValueError(f"invalid fixture handle {text!r}")
    return slot, generation


def cache_key(text):
    scope, key = text.split(":", 1)
    return number(scope), handle(key)


def event(line):
    fields, bindings, frames, carrier, entries = line.split(" |")
    marker, kind, scope, term, result = fields.split()
    if marker != MARK.strip() or kind not in {"miss", "hit", "before", "after"}:
        raise ValueError("invalid event header")
    table = {}
    for entry in entries.split():
        k, v = entry.split("=")
        k = cache_key(k)
        if k in table:
            raise ValueError("duplicate map key in Rust snapshot")
        table[k] = handle(v)
    return Event(
        kind,
        (number(scope), handle(term)),
        None if result == "-" else handle(result),
        tuple(map(handle, bindings.split())),
        tuple(map(cache_key, frames.split())),
        None if carrier.strip() == "-" else handle(carrier.strip()),
        table,
    )


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def intervals(lines):
    runs = {}
    active = None
    for line in lines:
        if line.startswith(MARK + "begin "):
            name = line.removeprefix(MARK + "begin ")
            require(active is None and name not in runs, "overlapping or repeated public calls")
            runs[name] = []
            active = name
        elif line.startswith(MARK + "end "):
            require(active == line.removeprefix(MARK + "end "), "mismatched public call end")
            active = None
        elif active is not None:
            runs[active].append(line)
    require(active is None and set(runs) == {"application", "variable", "shared"}, "missing public call")
    return runs


def replay_forest(lines):
    from soundness.arena_tree.scope_observer import keys, snapshot

    require(lines and lines[0].split()[:2] == ["observed-scope", "start"], "missing fresh cache")
    base = tuple(keys(lines[0].split()[2:]))
    pending, finished, writes = [], [], []
    table, scope, writing = {}, None, None
    for line in lines[1:]:
        if line.startswith("observed-scope lookup "):
            require(scope is None and writing is None, "unexpected interleaved scope call")
            scope = snapshot(line)
            continue
        e = event(line)
        if writing is not None:
            prev, start, children = writing
            require(
                e.kind == "after"
                and (e.key, e.result, e.bindings, e.pending, e.carrier)
                == (prev.key, prev.result, prev.bindings, prev.pending, prev.carrier),
                "changed Remember before insertion",
            )
            require(e.key not in table, "successful fixture overwrote an existing key")
            table[e.key] = e.result
            require(e.table == table, "wrong post-insertion table")
            writes.append((e.key, e.result))
            writing = None
            call = Call("miss", start.key, start.bindings, e.result, start.carrier, tuple(children))
        else:
            require(e.table == table, "unexpected cache state before operation")
            if e.kind == "before":
                require(
                    scope is None and pending and e.result is not None, "Remember without a suspended miss"
                )
                start, children = pending.pop()
                require(
                    (start.key, start.bindings, start.carrier) == (e.key, e.bindings, e.carrier),
                    "Remember resumed a different request",
                )
                require(
                    e.pending == tuple(s.key for s, _ in pending), "Remember resumed under different parents"
                )
                writing = (e, start, children)
                continue
            require(e.kind in {"hit", "miss"}, "write without matching before snapshot")
            require(e.pending == tuple(s.key for s, _ in pending), "wrong pending inference frames")
            require(e.bindings[: len(base)] == base, "lookup changed session base")
            if scope is None:
                require(e.key[0] == 0, "closed lookup selected a nonzero scope")
            else:
                require(
                    (scope.scope, scope.subject, tuple(scope.stack)) == (e.key[0], e.key[1], e.bindings),
                    "lookup used a different open-scope receipt",
                )
                scope = None
            if e.kind == "miss":
                require(e.result is None and e.key not in table, "miss on an occupied cache key")
                pending.append((e, []))
                continue
            require(
                e.result is not None and table.get(e.key) == e.result, "hit without the exact earlier write"
            )
            call = Call("hit", e.key, e.bindings, e.result, e.carrier, ())
        if pending:
            pending[-1][1].append(call)
        else:
            finished.append(call)
    require(not pending and writing is None and scope is None, "unfinished public root")
    return base, finished, writes


def replay(lines):
    base, calls, writes = replay_forest(lines)
    require(len(calls) == 1, "unfinished public root")
    return base, calls[0], writes


def fixture_rows(lines, name):
    from soundness.arena_tree.scope_observer import keys

    (start,) = (i for i, s in enumerate(lines) if s == "physical case " + name)
    rows = {}
    for line in lines[start + 1 :]:
        if line.startswith("physical roots "):
            return keys(line.split()[2:]), rows
        if line.startswith("physical row "):
            _, _, slot, gen, tag, *args = line.split()
            h = handle(f"{slot}:{gen}")
            require(h not in rows, "duplicate emitted physical row")
            rows[h] = (tag, tuple(keys(args)) if tag in {"lam", "pi", "app"} else tuple(map(number, args)))
        elif line.startswith("physical case "):
            break
    raise ValueError("missing emitted roots for " + name)


def check_calls(runs, baseline):
    lines = baseline.splitlines()

    def call(h, ty, bindings=(), scope=0, children=(), kind="miss", carrier=None):
        return Call(kind, (scope, h), tuple(bindings), ty, carrier, tuple(children))

    shared_roots, rows = fixture_rows(lines, "leafcache")
    dom, _, succ, *_ = shared_roots

    def unique(row):
        (result,) = (key for key, value in rows.items() if value == row)
        return result

    parent, result = unique(("lam", (dom, dom))), unique(("pi", (dom, succ)))
    expected_shared = call(parent, result, children=[call(dom, succ), call(dom, succ, [dom], kind="hit")])

    (old, annotation, young, var, lam), _ = fixture_rows(lines, "varbefore")
    (value, parent_type, domain_type), _ = fixture_rows(lines, "varafter")
    base = (old, annotation)
    expected_var = call(
        lam, parent_type, base, children=[call(young, domain_type, base), call(var, value, (*base, young), 1)]
    )

    (u0, u1, sort, a, f, pi, x, app, lam, result, _, carrier, ty, _, _), _ = fixture_rows(
        lines, "inferenceTree"
    )
    inside = (a,)
    body = call(
        app,
        a,
        inside,
        1,
        children=[
            call(f, pi, inside),
            call(x, a, inside, 1),
            call(a, sort, inside, kind="hit"),
            call(carrier, ty, inside, carrier=carrier),
        ],
    )
    expected_app = call(lam, result, children=[call(a, sort), body])
    for name, prefix, expected in (
        ("shared", (), expected_shared),
        ("variable", base, expected_var),
        ("application", (), expected_app),
    ):
        actual_base, root, _ = runs[name]
        require(actual_base == prefix and root == expected, "different public inference tree for " + name)


def controls(data):
    shared = data["shared"]
    (hit,) = (line for line in shared if line.startswith(MARK + "hit "))
    # Change the result returned by the actual hit, retaining its intact before-map.
    pieces = hit.split(" |")
    head = pieces[0].split()
    head[-1] = head[-2]
    wrong_hit = " |".join((" ".join(head), *pieces[1:]))

    def refused(lines, message):
        try:
            replay(lines)
        except ValueError as error:
            require(str(error) == message, f"unexpected refusal: {error}")
        else:
            raise ValueError("the altered observation was accepted")

    refused([wrong_hit if s == hit else s for s in shared], "hit without the exact earlier write")
    variable = data["variable"].copy()
    first, second, *_ = [i for i, s in enumerate(variable) if s.startswith(MARK + "after ")]
    variable[first], variable[second] = variable[second], variable[first]
    refused(variable, "changed Remember before insertion")

    app = data["application"].copy()
    (idx,) = (i for i, s in enumerate(app) if s.startswith(MARK + "after ") and event(s).carrier)
    before = event(app[idx - 1])
    # Remove the newly inserted comparison result from only its post-snapshot.
    app[idx] = app[idx].rsplit(" |", 1)[0] + " |" + app[idx - 1].rsplit(" |", 1)[1]
    require(before.kind == "before", "missing carrier pre-state")
    refused(app, "wrong post-insertion table")

    # Keep every term, result and table intact. Removing the application
    # from the carrier's live parents flattens the trace. Replacing it with
    # the earlier domain keeps the height while changing the actual caller.
    (idx,) = (
        i
        for i, line in enumerate(data["application"])
        if line.startswith(MARK + "miss ") and event(line).carrier
    )
    source = data["application"]
    fields = source[idx].split(" |")
    parents = fields[2].split()
    domain = event(next(line for line in source if line.startswith(MARK + "after "))).key
    require(len(parents) == 2, "expected two active callers at the comparison carrier")
    other = f"{domain[0]}:{domain[1][0]}:{domain[1][1]}"
    for changed in (parents[:-1], [parents[0], other]):
        altered = fields.copy()
        altered[2] = " " + " ".join(changed)
        refused(source[:idx] + [" |".join(altered)] + source[idx + 1 :], "wrong pending inference frames")


def subtree_heights(call):
    children = [subtree_heights(child) for child in call.children]
    return [
        1 + max((heights[0] for heights in children), default=0),
        *(h for heights in children for h in heights),
    ]


def lean_key(h):
    return f"⟨{h[0]},{h[1]}⟩"


def lean_list(values):
    return "[" + ",".join(values) + "]"


def observed_events(lines, local_context):
    """Project the already replayed driver events. Use the actual call to scope()
    to distinguish an open lookup in scope zero from a closed one."""
    emitted = []
    levels = []
    requests = []
    opened = False
    for line in lines[1:]:
        if line.startswith("observed-scope lookup "):
            opened = True
            continue
        item = event(line)
        if item.kind == "before":
            continue
        if item.kind == "after":
            emitted.append(f".store {requests.pop()} {lean_key(item.result)}")
            continue
        bindings = lean_list(map(lean_key, item.bindings))
        context = local_context(item.bindings, bindings)
        scope, subject = item.key
        request = f"⟨{context},{lean_key(subject)},{str(not opened).lower()},{scope}⟩"
        opened = False
        levels.append(len(item.pending) + 1)
        if item.kind == "miss":
            requests.append(request)
            emitted.append(f".miss {bindings} {request}")
        else:
            emitted.append(f".hit {bindings} {request} {lean_key(item.result)}")
    return lean_list(emitted), levels


def check(observed, baseline):
    from soundness.arena_tree.check_journal import without_marks

    observed = without_marks(observed)
    # The ordinary client must emit exactly the same public results with or without hooks.
    def public(text):
        return [s for s in text.splitlines() if not s.startswith((MARK, "observed-scope ", "mbx["))]

    require(public(observed) == public(baseline), "observer changed public results")
    data = intervals(observed.splitlines())
    runs = {name: replay(lines) for name, lines in data.items()}
    check_calls(runs, baseline)
    controls(data)

    def write(pair):
        (scope, h), ty = pair
        return f"(({scope},{lean_key(h)}),{lean_key(ty)})"

    proof = (HERE / "ObservedCacheWrites.lean.in").read_text(encoding="utf8")
    for name in ("variable", "shared"):
        proof = proof.replace(f"@@{name.upper()}_WRITES@@", lean_list(map(write, runs[name][2])))
    typed_events, _ = observed_events(data["shared"], lambda ks, _: "bodyCtx" if ks else "outerCtx")
    hit = runs["shared"][1].children[1]
    proof = proof.replace("@@SHARED_EVENTS@@", typed_events)
    proof = proof.replace("@@HIT_KEY@@", f"({hit.key[0]},{lean_key(hit.key[1])})")
    proof = proof.replace("@@HIT_RESULT@@", lean_key(hit.result))

    depth = (HERE / "InferenceDepthExample.lean.in").read_text(encoding="utf8")
    for name, (_, root, _) in runs.items():
        events, levels = observed_events(data[name], lambda _, bindings: bindings)
        heights = subtree_heights(root)
        require(
            len(heights) == len(levels) and max(levels) == heights[0],
            "tree height disagrees with the recorded pending frames",
        )
        for field, value in (
            ("EVENTS", events),
            ("LEVELS", lean_list(map(str, levels))),
            ("HEIGHTS", lean_list(map(str, heights))),
            ("PEAK", str(max(levels))),
        ):
            depth = depth.replace(f"@@{name.upper()}_{field}@@", value)
    from soundness.arena_tree.scope_observer import lean_lookup, snapshot

    base = runs["variable"][0]
    snapshots = [snapshot(line) for line in data["variable"] if line.startswith("observed-scope lookup ")]
    calls = (f"⟨{lean_list(map(lean_key, call.stack))},{call.scope}⟩" for call in snapshots)
    edges = (f"({parent},{lean_key(binding)})" for _, parent, binding in snapshots[-1].edges)
    samples = (f"⟨{lean_key(call.subject)},{lean_list(map(lean_key, call.stack))},{lean_lookup(call)}⟩"
               for call in snapshots)
    depth = depth.replace("@@VARIABLE_SAMPLES@@", lean_list(samples))
    depth = depth.replace("@@VARIABLE_BASE@@", lean_list(map(lean_key, base)))
    depth = depth.replace("@@VARIABLE_CALLS@@", lean_list(calls)).replace(
        "@@VARIABLE_EDGES@@", lean_list(edges)
    )
    return proof + "\n" + depth


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("observed", type=Path)
    cli.add_argument("baseline", type=Path)
    args = cli.parse_args()
    check(args.observed.read_text(encoding="utf8"), args.baseline.read_text(encoding="utf8"))
    print("Validated three public inference calls, every lookup and write, and five refused controls.")
