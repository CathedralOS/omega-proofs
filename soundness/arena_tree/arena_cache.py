"""Render the observed cache on each side of application substitution and Pi allocation."""

from pathlib import Path

from soundness.arena_tree import cache_journal as journal
from soundness.arena_tree.check_journal import without_marks


def render(observed, baseline):
    raw = journal.intervals(without_marks(observed).splitlines())["application"]
    _, root, writes = journal.replay(raw)
    roots, _ = journal.fixture_rows(baseline.splitlines(), "inferenceTree")
    _, _, domain_type, domain, _, _, variable, app, lam, result, _, carrier, successor, _, _ = roots
    journal.require(root.key[1] == lam and root.result == result, "wrong recorded lambda")
    events = [journal.event(line) for line in raw if line.startswith(journal.MARK)]

    def at(term, kind):
        (event,) = (e for e in events if e.key[1] == term and e.kind == kind)
        return event

    before, returned = at(carrier, "miss"), at(carrier, "after")
    sub, app_return = at(app, "before"), at(app, "after")
    inserted, final = at(lam, "before"), at(lam, "after")
    journal.require(before.carrier == carrier and returned.result == successor, "wrong private carrier")
    journal.require(sub.result == domain and sub.table == returned.table, "substitution lost carrier state")
    journal.require(inserted.result == result and inserted.table == app_return.table, "Pi lost application state")

    def table(snapshot):
        entries = [(key,value) for key,value in writes if key in snapshot]
        journal.require(dict(entries) == snapshot, "wrong Rust cache snapshot")
        expr = "empty"
        for (scope,key),value in entries:
            expr = f"(put {expr} ({scope},{journal.lean_key(key)}) {journal.lean_key(value)})"
        return expr

    text = Path(__file__).with_name("ArenaCacheExample.lean.in").read_text(encoding="utf8")
    for label, value in {"domain": domain, "domainType": domain_type, "variableKey": variable, "appKey": app, "lambdaKey": lam,
                         "piResult": result, "carrier": carrier, "successor": successor}.items():
        text = text.replace(f"@@{label}@@", journal.lean_key(value))
    for label, snapshot in {"before": before, "returned": returned, "appReturn": app_return, "final": final}.items():
        text = text.replace(f"@@{label}@@", table(snapshot.table))
    return text
