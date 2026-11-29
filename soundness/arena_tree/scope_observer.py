"""Observe the public lambda's cache in a scratch copy of the kernel package."""

from dataclasses import dataclass, replace
import json
from pathlib import Path
import shutil
import tempfile
import tomllib

import verify
from soundness.arena_tree import arena_cache, arena_summary, cache_journal, check_journal, named_heap, scheduler_observer
from soundness.ground.declarations import KERNEL

HERE = Path(__file__).resolve().parent
SOURCE = "ordinary_cases.rs"
COMPANIONS = ("ordinary_row.rs", "pi_comparison.rs", "binder_writes.rs", "inference_tree.rs")
MARK = "observed-scope "


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"expected one scope observation point at {old!r}")
    return source.replace(old, new)


def instrument(source):
    observer = (HERE / "scope_observer.rs.in").read_text(encoding="utf8")
    under = "        fn under(context: &Context) -> Self {\n"
    result = replace_once(source, under, observer + "\n" + under + "            Self::observe_scope(context, None);\n")
    site = "                    inferred_types.scope(&context)\n"
    result = replace_once(result, site, site.replace("inferred_types.scope(&context)",
        "let actual = inferred_types.scope(&context);\n"
        "                    InferredTypes::observe_scope(&context, Some((inferred_types, term, actual)));\n"
        "                    actual"))
    return check_journal.instrument(cache_journal.instrument(result, replace_once), replace_once)


def scratch_kernel(compiler, directory):
    original = compiler / KERNEL
    dest = directory / "kernel"
    shutil.copytree(original, dest)
    typing = dest / "typing.rs"
    typing.write_text(instrument(typing.read_text(encoding="utf8")), encoding="utf8")

    term = dest / "term.rs"
    term.write_text(arena_summary.instrument_term(term.read_text(encoding="utf8"), replace_once), encoding="utf8")

    named_heap.instrument_kernel(dest, replace_once)
    typing.write_text(scheduler_observer.instrument(typing.read_text(encoding="utf8"), replace_once), encoding="utf8")

    # Keep the production dependency packages in their original workspace.
    # The copy inherits its edition, version, and license from this tiny root.
    manifest = dest / "Cargo.toml"
    text = manifest.read_text(encoding="utf8")
    for dep in tomllib.loads(text)["dependencies"].values():
        relative = dep["path"]
        text = replace_once(text, f'path = "{relative}"', f'path = {json.dumps((original / relative).resolve().as_posix())}')
    workspace = tomllib.loads((compiler / "Cargo.toml").read_text(encoding="utf8"))["workspace"]["package"]
    text += "\n[workspace]\n[workspace.package]\n" + "".join(
        f"{name} = {json.dumps(workspace[name])}\n" for name in ("edition", "license", "version")
    )
    manifest.write_text(text, encoding="utf8")
    return dest


def run(compiler, out, baseline):
    """Run after run_public. Return the Lean fixture and both measured scheduler traces."""
    compiler, out = Path(compiler).resolve(), Path(out).resolve()
    with tempfile.TemporaryDirectory(prefix="scope-observer-", dir=out) as temp:
        scratch = Path(temp)
        kernel = scratch_kernel(compiler, scratch)
        public = scratch / "public"
        public.mkdir()
        original_manifest = (out / "public/Cargo.toml").read_text(encoding="utf8")
        manifest = replace_once(original_manifest, (compiler / KERNEL).as_posix(), kernel.as_posix())
        (public / "Cargo.toml").write_text(manifest, encoding="utf8")
        for name in (SOURCE, *COMPANIONS):
            source = (HERE / name).read_text(encoding="utf8")
            source = cache_journal.mark_client(name, source, replace_once)
            source = check_journal.mark_client(name, source, replace_once)
            source = arena_summary.mark_client(name, source, replace_once)
            source = named_heap.mark_client(name, source, replace_once)
            (public / name).write_text(scheduler_observer.mark_client(name, source, replace_once), encoding="utf8")
        observed = verify.run([
            "mbx", "run", "--offline", "--quiet", "--manifest-path", public / "Cargo.toml",
            "--target-dir", HERE.parents[1] / "receiver/target", "--example", "trees",
        ], cwd=compiler)
    (out / "observed-scopes.log").write_text(observed, encoding="utf8")
    scheduler = scheduler_observer.capture(observed, baseline)
    scheduler_observer.controls(observed, baseline)
    observed, named = named_heap.process(scheduler_observer.stripped(observed), baseline)
    observed, summaries = arena_summary.process(observed, baseline)
    checks = check_journal.check(observed, baseline)
    plain = "\n".join(line for line in observed.splitlines()
                      if not line.startswith((cache_journal.MARK, check_journal.MARK)))
    base, calls = parse(plain, baseline)
    controls(base, calls, baseline)
    journal = cache_journal.check(observed, baseline)
    return render(base, calls, public_result(baseline)) + "\n" + journal + "\n" + checks + "\n" + arena_cache.render(observed, baseline) + "\n" + summaries + "\n" + named, scheduler


def keys(tokens):
    if len(tokens) % 2 or any(not x.isascii() or not x.isdecimal() or int(x) >= 2**32 for x in tokens):
        raise ValueError("invalid generational binding handle")
    return list(zip(map(int, tokens[::2]), map(int, tokens[1::2]), strict=True))


def interval(lines):
    begin = lines.index("physical case varbefore") + 1
    end = lines.index("physical case varafter", begin)
    roots, = (i for i in range(begin, end) if lines[i].startswith("physical roots "))
    return keys(lines[roots].split()[2:]), lines[roots+1:end]


@dataclass(frozen=True)
class Lookup:
    subject: tuple
    scope: int
    stack: list
    edges: list   # (assigned ID, parent ID, binding)
    active: list  # (binding, assigned ID)


def number(token):
    if not token.isascii() or not token.isdecimal():
        raise ValueError("invalid scope number")
    return int(token)


def records(fields, width):
    tokens = fields.split()
    if len(tokens) % width:
        raise ValueError("incomplete interner snapshot row")
    for pos in range(0, len(tokens), width):
        yield tokens[pos:pos+width]


def snapshot(line):
    header, marker, rest = line.partition(" edges")
    edges, active_marker, active = rest.partition(" active")
    tag, op, slot, generation, scope, *binders = header.split()
    if (tag, op) != ("observed-scope", "lookup") or not marker or not active_marker:
        raise ValueError("unexpected open scope event")
    subject, = keys([slot, generation])
    entries = []
    for assigned, parent, slot, generation in records(edges, 4):
        binding, = keys([slot, generation])
        assigned = number(assigned)
        if assigned != len(entries) + 1:
            raise ValueError("scope map IDs are not contiguous in allocation order")
        entries.append((assigned, number(parent), binding))
    chain = []
    for slot, generation, assigned in records(active, 3):
        binding, = keys([slot, generation])
        chain.append((binding, number(assigned)))
    return Lookup(subject, number(scope), keys(binders), entries, chain)


def parse(observed, baseline):
    lines = observed.splitlines()
    # Compare every public product, including the parent type and scratch rows.
    ordinary = [line for line in lines if not line.startswith((MARK, "mbx["))]
    original = [line for line in baseline.splitlines() if not line.startswith("mbx[")]
    if ordinary != original:
        raise ValueError("instrumented Rust run changed public client output")
    _, captured = interval(lines)
    if not captured or not captured[0].startswith(MARK + "start"):
        raise ValueError("missing public lambda cache session start")
    tag, start, *args = captured[0].split()
    if (tag, start) != ("observed-scope", "start"):
        raise ValueError("unexpected cache session start")
    base = keys(args)
    calls = [snapshot(line) for line in captured[1:]]
    validate(base, calls, baseline)
    return base, calls


def validate(base, calls, baseline):
    (oldest, stored, youngest, variable, parent), _ = interval(baseline.splitlines())
    if base != [oldest, stored]:
        raise ValueError("scope observer reported a different initial binder stack")
    if calls != [Lookup(parent, 0, base, [], []),
                 Lookup(variable, 1, [*base, youngest], [(1, 0, youngest)], [(youngest, 1)])]:
        raise ValueError("scope observer reported different public lambda lookups")


def controls(base, calls, baseline):
    first, second = calls
    youngest = second.stack[-1]
    wrong_generation = (youngest[0], youngest[1] ^ 1)
    for wrong in (
        replace(second, scope=first.scope),
        replace(second, stack=[*second.stack[:-1], wrong_generation]),
        replace(second, edges=[]),
        replace(second, edges=[(1, 1, youngest)]),
        replace(second, active=[(wrong_generation, 1)]),
    ):
        try:
            validate(base, [first, wrong], baseline)
        except ValueError as error:
            if str(error) != "scope observer reported different public lambda lookups":
                raise
        else:
            raise AssertionError("changed Rust scope observation was accepted")


def public_result(baseline):
    lines = baseline.splitlines()
    first = lines.index("physical case varafter")
    roots = next(line for line in lines[first+1:] if line.startswith("physical roots "))
    _, parent, _ = keys(roots.split()[2:])
    return parent


def lean_lookup(call):
    key = cache_journal.lean_key
    edges = ",".join(f"({parent},{key(binding)})" for _, parent, binding in call.edges)
    active = ",".join(f"({key(binding)},{scope})" for binding, scope in call.active)
    return f"⟨[{edges}],[{active}],{call.scope}⟩"


def render(base, calls, result):
    def key(h):
        return f"⟨{h[0]},{h[1]}⟩"
    def stack(hs):
        return "[" + ",".join(map(key, hs)) + "]"
    observed = "[" + ",".join(f"({key(c.subject)},⟨{stack(c.stack)},{c.scope}⟩)" for c in calls) + "]"
    template = (HERE / "ObservedScopeExample.lean.in").read_text(encoding="utf8")
    return (template.replace("@@OBSERVED_BASE@@", stack(base)).replace("@@OBSERVED_CALLS@@", observed)
        .replace("@@PARENT_SNAPSHOT@@", lean_lookup(calls[0])).replace("@@CHILD_SNAPSHOT@@", lean_lookup(calls[1]))
        .replace("@@OBSERVED_PARENT@@", key(calls[0].subject)).replace("@@OBSERVED_CHILD@@", key(calls[1].subject))
        .replace("@@OBSERVED_BINDER@@", key(calls[1].stack[-1])).replace("@@OBSERVED_RESULT@@", key(result)))
