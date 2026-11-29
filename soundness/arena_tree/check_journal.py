"""Observe both public check_type decisions on the shared named lambda's declared Pi."""

from pathlib import Path

from soundness.arena_tree import cache_journal as journal
from soundness.arena_tree.cache_journal import require

HERE = Path(__file__).resolve().parent
MARK = "check-journal "


def instrument(source, once):
    key = '|h: TermHandle| format!("{}:{}", h.arena_index(), h.generation())'
    lookup = "                let term = *term;"
    source = once(source, lookup, lookup + """
                let reason = match pending.last() {
                    Some(Pending::CheckExpected { .. }) => "expected",
                    Some(Pending::CheckLambdaDomain { .. }) => "annotation",
                    Some(Pending::CheckActual { .. }) => "actual",
                    Some(Pending::FormationDomain { .. }) => "domain",
                    Some(Pending::FormationCodomain { .. }) => "codomain",
                    Some(Pending::Conversion(comparison::Work::SharedSort(_))) => "carrier",
                    _ => "other",
                };
                println!("check-journal infer {reason} {}:{}", term.arena_index(), term.generation());""")
    conversion = "                Operation::Convert(query) => {"
    source = once(source, conversion, conversion + """
                    let key = """ + key + """;
                    println!("check-journal compare {} {} {}", key(query.terms.left),
                        key(query.terms.right), key(query.shared_type));""")
    result = """                    Some(Pending::Compared(conclusion)) => {
                        let equal = value.require_converted();"""
    return once(source, result, result + """
                        let reason = match &conclusion {
                            Compared::Annotation { .. } => "annotation",
                            Compared::Check { .. } => "check",
                            _ => "other",
                        };
                        println!("check-journal compared {reason} {equal}");""")


def mark_client(name, source, once):
    if name != "ordinary_cases.rs":
        return source
    positive = """mathematical_kernel::check_type(&mut arena, &context, named, ty, &mut Budget::default())
        .unwrap();"""
    negative = """let wrong_witness =
        mathematical_kernel::check_type(&mut arena, &context, alias, ty, &mut Budget::default());
    assert!(
        matches!(wrong_witness, Err(CoreError::TypeMismatch { expected, actual }) if expected == ty && actual == u)
    );"""
    for label, call in (("lambda", positive), ("wrong", negative)):
        source = once(source, call, f'println!("check-journal begin {label}");\n    {call}\n'
                      f'    println!("check-journal end {label}");')
    return source


def without_marks(text):
    return "\n".join(line for line in text.splitlines() if not line.startswith(MARK))


def intervals(text):
    result, active = {}, None
    for line in text.splitlines():
        if line.startswith(MARK + "begin "):
            name = line.removeprefix(MARK + "begin ")
            require(active is None and name not in result, "repeated or overlapping public check")
            result[name] = []
            active = name
        elif line.startswith(MARK + "end "):
            require(active == line.removeprefix(MARK + "end "), "wrong public check end")
            active = None
        elif active is not None:
            result[active].append(line)
    require(active is None and set(result) == {"lambda", "wrong"}, "missing public check")
    return result


def validate(name, lines, alias, universe, goal):
    records = [line for line in lines if not line.startswith(MARK)]
    base, forest, writes = journal.replay_forest(records)
    require(not base, "public check started under a binder")
    phase, active, done = [], None, []
    counts = {"lambda": 6, "wrong": 3}
    require(len(forest) == counts[name], "lost or misplaced top-level check callback")
    for line in lines:
        if line.startswith(MARK):
            tag, *fields = line.removeprefix(MARK).split()
            if tag == "infer":
                require(active is None, "new inference displaced an observed callback")
                reason, key = fields
                active = reason, journal.handle(key)
            elif tag == "compare":
                phase.append(("compare", *map(journal.handle, fields)))
            else:
                require(tag == "compared", "unexpected check operation")
                phase.append(("compared", *fields))
        elif line.startswith(journal.MARK):
            event = journal.event(line)
            if event.kind in {"miss", "hit"}:
                require(active is not None and active[1] == event.key[1], "wrong pending check callback")
                phase.append(active)
                if not event.pending:
                    done.append([event, None, active[0]])
                active = None
            if not event.pending and event.kind in {"hit", "after"}:
                done[-1][1] = event
    require(active is None and len(done) == len(forest), "unmatched public check callback")
    children = forest[0].children
    require(len(children) == 2 and all(not c.children for c in children), "wrong Pi formation children")
    require(all(not c.children for c in forest[1:]), "extra child in check continuation")
    goal_type, alias_type, universe_type = forest[0].result, children[0].result, children[1].result
    require(alias_type == universe and goal_type != goal and universe_type != universe,
            "unexpected type returned during Pi formation")
    inside = (alias,)
    initial = [("expected", goal), ("domain", alias), ("codomain", universe)]
    expected = [(goal, (), "miss"), (alias, (), "hit")]
    if name == "lambda":
        first_carrier, second_carrier = forest[2].key[1], forest[5].key[1]
        require(first_carrier != second_carrier, "body reused annotation comparison carrier")
        expected += [(first_carrier, (), "miss"), (universe, inside, "hit"),
                     (alias, inside, "hit"), (second_carrier, inside, "miss")]
        expected_phase = initial + [
            ("annotation", alias), ("compare", alias, alias, first_carrier),
            ("carrier", first_carrier), ("compared", "annotation", "true"),
            ("expected", universe), ("actual", alias), ("compare", universe, universe, second_carrier),
            ("carrier", second_carrier), ("compared", "check", "true")]
    else:
        carrier = forest[2].key[1]
        expected += [(carrier, (), "miss")]
        expected_phase = initial + [
            ("actual", alias), ("compare", universe, goal, carrier), ("carrier", carrier),
            ("compared", "check", "false")]
    require(phase == expected_phase, "wrong check continuation or comparison")
    for call, (handle, bindings, kind) in zip(forest, expected, strict=True):
        require((call.key, call.bindings, call.kind) == ((0, handle), bindings, kind),
                "wrong check callback root")
    require([(c.key,c.bindings,c.kind) for c in children] ==
            [((0,alias),(),"miss"), ((0,universe),inside,"miss")], "wrong Pi child bindings")
    require(all((c.carrier == c.key[1]) if role == "carrier" else (c.carrier is None)
                for c,(_,_,role) in zip(forest, done, strict=True)),
            "comparison carrier changed")
    return records, done, writes


def check(observed, baseline):
    def public(text):
        return [s for s in text.splitlines() if not s.startswith(
            (MARK, journal.MARK, "observed-scope ", "mbx["))]

    require(public(observed) == public(baseline), "instrumentation changed public check results")
    roots, rows = journal.fixture_rows(baseline.splitlines(), "leafcache")
    universe, alias = roots[0], roots[4]
    (goal,) = (h for h,row in rows.items() if row == ("pi", (alias,universe)))
    data = intervals(observed)
    runs = {name: validate(name, lines, alias, universe, goal) for name,lines in data.items()}
    positive = data["lambda"]
    # Drop the annotation hit and its continuation marker. The incoming table
    # and every remaining result stay intact, so map replay alone accepts it.
    index = next(i for i,s in enumerate(positive) if s.startswith(MARK + "infer annotation "))
    require(journal.event(positive[index+1]).kind == "hit", "annotation was not a direct cache hit")
    dropped = positive[:index] + positive[index+2:]
    swapped = [s.replace("infer annotation ", "infer actual ") if i == index else s
               for i,s in enumerate(positive)]
    for altered, reason in ((dropped, "lost or misplaced top-level check callback"),
                            (swapped, "wrong check continuation or comparison")):
        try:
            validate("lambda", altered, alias, universe, goal)
        except ValueError as error:
            require(str(error) == reason, f"unexpected changed-receipt refusal: {error}")
        else:
            raise ValueError("altered check callback was accepted")
    proof = (HERE / "CheckJournalExample.lean.in").read_text(encoding="utf8")
    for name, (records, callbacks, writes) in runs.items():
        events,_ = journal.observed_events(records, lambda _,bindings: bindings)
        def table(snapshot):
            # Retain the actual insertion order so function-valued tables
            # compare definitionally in Lean. Map replay checked every entry.
            entries = [(key,value) for key,value in writes if key in snapshot]
            require(dict(entries) == snapshot, "snapshot differs from observed writes")
            memo = "empty"
            for (scope,key),value in entries:
                memo = f"(put {memo} ({scope},{journal.lean_key(key)}) {journal.lean_key(value)})"
            return memo
        receipts, sites = [], []
        for opening, closing, role in callbacks:
            bindings = journal.lean_list(map(journal.lean_key, opening.bindings))
            scope,key = opening.key
            receipts.append(f"⟨{bindings},({scope},{journal.lean_key(key)}),{journal.lean_key(closing.result)},"
                            f"{table(opening.table)},{table(closing.table)}⟩")
            sites.append(f"(.{role},{journal.lean_key(key)})")
        proof = proof.replace(f"@@{name.upper()}_EVENTS@@", events)
        proof = proof.replace(f"@@{name.upper()}_ROOTS@@", journal.lean_list(receipts))
        proof = proof.replace(f"@@{name.upper()}_SITES@@", journal.lean_list(sites))
    return proof


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("observed", type=Path)
    cli.add_argument("baseline", type=Path)
    args = cli.parse_args()
    check(args.observed.read_text(encoding="utf8"), args.baseline.read_text(encoding="utf8"))
    print("Validated six top-level inference callbacks in the accepted check and three in the rejected check.")
