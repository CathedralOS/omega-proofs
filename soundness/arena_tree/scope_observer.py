"""Observe the public lambda's cache in a scratch copy of the kernel package."""

import json
from pathlib import Path
import shutil
import tempfile
import tomllib

import verify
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
    return replace_once(result, site, site.replace("inferred_types.scope(&context)",
        "let actual = inferred_types.scope(&context);\n"
        "                    InferredTypes::observe_scope(&context, Some((term, actual)));\n"
        "                    actual"))


def scratch_kernel(compiler, directory):
    original = compiler / KERNEL
    dest = directory / "kernel"
    shutil.copytree(original, dest)
    typing = dest / "typing.rs"
    typing.write_text(instrument(typing.read_text(encoding="utf8")), encoding="utf8")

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
    """Run after run_public. Return the checked Lean fragment for this run."""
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
            shutil.copyfile(HERE / name, public / name)
        observed = verify.run([
            "mbx", "run", "--offline", "--quiet", "--manifest-path", public / "Cargo.toml",
            "--target-dir", HERE.parents[1] / "receiver/target", "--example", "trees",
        ], cwd=compiler)
    (out / "observed-scopes.log").write_text(observed, encoding="utf8")
    base, calls = parse(observed, baseline)
    controls(base, calls, baseline)
    return render(base, calls, public_result(baseline))


def keys(tokens):
    if len(tokens) % 2 or any(not x.isascii() or not x.isdecimal() or int(x) >= 2**32 for x in tokens):
        raise ValueError("invalid generational binding handle")
    return list(zip(map(int, tokens[::2]), map(int, tokens[1::2]), strict=True))


def interval(lines):
    begin = lines.index("physical case varbefore") + 1
    end = lines.index("physical case varafter", begin)
    roots, = (i for i in range(begin, end) if lines[i].startswith("physical roots "))
    return keys(lines[roots].split()[2:]), lines[roots+1:end]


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
    calls = []
    for line in captured[1:]:
        tag, op, slot, generation, scope, *binders = line.split()
        if (tag, op) != ("observed-scope", "lookup") or not scope.isascii() or not scope.isdecimal():
            raise ValueError("unexpected open scope event")
        subject, = keys([slot, generation])
        calls.append((subject, int(scope), keys(binders)))
    validate(base, calls, baseline)
    return base, calls


def validate(base, calls, baseline):
    (oldest, stored, youngest, variable, parent), _ = interval(baseline.splitlines())
    if base != [oldest, stored]:
        raise ValueError("scope observer reported a different initial binder stack")
    if calls != [(parent, 0, base), (variable, 1, [*base, youngest])]:
        raise ValueError("scope observer reported different public lambda lookups")


def controls(base, calls, baseline):
    first, second = calls
    h, scope, stack = second
    for wrong in ((h, first[1], stack), (h, scope, [*stack[:-1], (stack[-1][0], stack[-1][1] ^ 1)])):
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


def render(base, calls, result):
    def key(h):
        return f"⟨{h[0]},{h[1]}⟩"
    def stack(hs):
        return "[" + ",".join(map(key, hs)) + "]"
    observed = "[" + ",".join(f"({key(h)},⟨{stack(hs)},{scope}⟩)" for h, scope, hs in calls) + "]"
    template = (HERE / "ObservedScopeExample.lean.in").read_text(encoding="utf8")
    return (template.replace("@@OBSERVED_BASE@@", stack(base)).replace("@@OBSERVED_CALLS@@", observed)
        .replace("@@OBSERVED_PARENT@@", key(calls[0][0])).replace("@@OBSERVED_CHILD@@", key(calls[1][0]))
        .replace("@@OBSERVED_BINDER@@", key(calls[1][2][-1])).replace("@@OBSERVED_RESULT@@", key(result)))
