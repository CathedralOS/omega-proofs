"""Source-linked refinement of the generation-checked base-scope Vec and scoped map.

The model uses std's successful Vec get/resize/set and HashMap get/insert
semantics. The pinned MIR digests cover both method bodies after removal of
storage lifetime annotations; machine allocation failure and overflow do not
produce successful writes. A dense slot is a u32 arena index on the checked
64-bit host.
"""
import hashlib
import tempfile
from pathlib import Path

from soundness.driver_flow.handle_values import method
from soundness.driver_flow.mir import Graph
from soundness.inference_cache.check import TYPING, checked_body, one
from soundness.strengthening.grant_consistency_check import check_module

HERE = Path(__file__).resolve().parent
READ = """if scope.0 == SCOPE {
    let (generation, ty) = self.scope_zero.get(term.arena_index() as usize).copied().flatten()?;
    (generation == term.generation()).then_some(ty)
} else { self.types.get(&(scope, term)).copied() }"""
WRITE = """if scope.0 == SCOPE {
    let slot = term.arena_index() as usize;
    if slot >= self.scope_zero.len() { self.scope_zero.resize(slot + 1, None); }
    self.scope_zero[slot] = Some((term.generation(), ty));
} else { self.types.insert((scope, term), ty); }"""
SIGNATURES = {
    "get": "(_1: &InferredTypes, _2: InferenceScope, _3: Handle<Term>) -> Option<Handle<Term>>",
    "insert": "(_1: &mut InferredTypes, _2: InferenceScope, _3: Handle<Term>, _4: Handle<Term>) -> ()",
}
DIGEST = {
    "get": "a5d636a4d4523f6b96ee19268505883d960c42aed6941e194988dfdabf5211ba",
    "insert": "e3ce8797c475733af68d2f7f08414f82be3357a9f38adbb3fc39ef591d2dd94c",
}


def compiled(mir, name):
    graph = Graph(method(mir, name, SIGNATURES[name]))
    blocks = []
    for index, block in sorted(graph.blocks.items()):
        instructions = [line for line in block if not line.startswith(("StorageLive(", "StorageDead("))]
        blocks.append("\n".join([f"bb{index}:", *instructions]))
    code = "\n".join(blocks)
    digest = hashlib.sha256(code.encode()).hexdigest()
    if digest != DIGEST[name]:
        raise ValueError(f"Unreviewed compiled {name} {digest}")
    return one("\n".join(graph.blocks[0]), r"Eq\(move _\d+, const (\d+)_usize\)")


def project(source, mir):
    values = {}
    for name, expected, tag in (("get", READ, "READ_SCOPE"), ("insert", WRITE, "WRITE_SCOPE")):
        body = one(source, rf"        fn {name}\(&(?:mut )?self, scope: InferenceScope, [^\n]+? \{{\n(.*?)^        \}}")
        matched = compiled(mir, name)
        checked_body(body, expected.replace("SCOPE", matched), f"{name} scoped cache")
        values[tag] = matched
    source_route = one(source,
        r"let scope = if arena.required_bindings\(term\) == Some\((\d+)\) \{\s*InferenceScope\((\d+)\)"
        r"\s*\} else \{\s*inferred_types.scope\(&context\)\s*\};\s*if let Some\(ty\) = inferred_types.get\(scope, term\)")
    values["CLOSED"], values["BASE"] = source_route
    one(source, r"Some\(Pending::RememberInference \{ scope, term \}\) => \{\s*let ty = value.require_inferred\(\);"
        r"\s*inferred_types.insert\(scope, term, ty\);")
    template = (HERE / "ScopedStore.lean.in").read_text(encoding="utf8")
    for tag, val in values.items():
        template = template.replace(f"@@{tag}@@", val)
    return template


def controls(source, mir):
    for original, change in (
        ("(generation == term.generation()).then_some(ty)", "(generation != term.generation()).then_some(ty)"),
        ("self.scope_zero.resize(slot + 1, None)", "self.scope_zero.resize(slot, None)"),
        ("self.types.insert((scope, term), ty)", "self.types.insert((InferenceScope(0), term), ty)"),
        ("inferred_types.get(scope, term)", "inferred_types.get(InferenceScope(0), term)"),
    ):
        if source.count(original) != 1:
            raise ValueError("No unique scoped-cache mutation point: " + original)
        try:
            project(source.replace(original, change), mir)
        except ValueError:
            continue
        raise AssertionError(f"Accepted scoped cache mutation {change}")
    code = method(mir, "get", SIGNATURES["get"])
    reject = code.replace("::then_some::<Handle<Term>>", "::missing_generation_test::<Handle<Term>>")
    if reject == code:
        raise ValueError("Compiled cache generation test is missing")
    try:
        project(source, mir.replace(code, reject))
    except ValueError:
        return
    raise AssertionError("Accepted compiled generation-test mutation")


def check_current(run, compiler, mir):
    source = (Path(compiler) / TYPING).read_text(encoding="utf8")
    rendered = project(source, mir)
    controls(source, mir)
    standard = ("propext", "Quot.sound")
    ns = "Omega.Strengthening.Runtime.ScopedStore."
    with tempfile.TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        (scratch / "ScopedStore.lean").write_text(rendered, encoding="utf8")
        check_module(run, "ScopedStore", {
            **{ns + name: standard for name in ("insert_agrees", "fold_agrees", "snapshot_fold")},
            ns + "generation_overwrite": ("propext",),
        }, scratch)
    check_module(run, "ScopedStoreHistory", {
        **{ns + name: standard for name in ("from_empty", "readable_unique")},
        ns + "from_allocator": ("propext", "Classical.choice", "Quot.sound"),
    }, HERE)
