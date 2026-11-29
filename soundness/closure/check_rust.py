"""Bind the closure edge and frontier proof to the reviewed Omega kernel and arena Rust blobs."""
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
KERNEL = "source-rust/subsystems/compiler/psi/semantics/proofs/mathematical/"
BLOBS = {"term.rs": "7e6eba1ae313e134feae22aefa0662d68a3526f0",
         "signature.rs": "3e79e7eb1e5c432b467c3dc456dc9bc4522cc1a1",
         "certificate.rs": "c87e097be133743b92571bdf87d2ecb0296716d6"}
VERUS = "0.2026.11.22.1ce6a59"


def compact(s):
    return re.sub(r"\s+", "", s)


def unique(text, pattern):
    hits = re.findall(pattern, text, re.M | re.S)
    if len(hits) != 1:
        raise ValueError(f"expected one match for {pattern}, found {len(hits)}")
    return hits[0]


def exact(text, fragment):
    if compact(text).count(compact(fragment)) != 1:
        raise ValueError(f"unexpected Rust operation: {fragment}")


def whole_body(text, fragment):
    if compact(text) != compact(fragment):
        raise ValueError("unsupported control flow in the reviewed traversal")


def read_sources(compiler):
    def git(*args):
        return subprocess.check_output(["git", "-C", compiler, *args], text=True).strip()
    revision = (ROOT / "omega-revision").read_text().strip()
    if git("rev-parse", "HEAD") != revision:
        raise ValueError("checkout differs from project pin")
    arena_path = "source-rust/foundation/arena/src/arena.rs"
    files = {KERNEL + name: blob for name, blob in BLOBS.items()}
    files[arena_path] = "a165454b5fa3f405799fc521a409fb2db5f2a99d"
    for path, blob in files.items():
        if git("rev-parse", revision + ":" + path) != blob or git("hash-object", "--path", path, path) != blob:
            raise ValueError(f"reviewed closure source changed: {path}")
    arena = (compiler / arena_path).read_text(encoding="utf-8")
    exact(arena, "pub struct Handle<T> { arena_index: u32, generation: u32, marker: PhantomData<fn() -> T>, }")
    exact(arena, "fn eq(&self, other: &Self) -> bool { self.arena_index == other.arena_index && self.generation == other.generation }")
    exact(arena, "fn hash<H: Hasher>(&self, state: &mut H) { self.arena_index.hash(state); self.generation.hash(state); }")
    exact(arena, 'match self.try_get(handle) { Some(item) => item, None if !handle.is_valid() => &self.dummy, None => refuse_unresolved("get", handle.arena_index(), handle.generation()), }')
    return {name: (compiler / KERNEL / name).read_text(encoding="utf-8") for name in BLOBS}


def enum_cases(definition):
    content = definition.split("{", 1)[1].rsplit("}", 1)[0]
    pattern = r"\s*(\w+)\s*(?:\((\w+)\)|\{([^}]*)\})?\s*,"
    result = []
    while content.strip():
        m = re.match(pattern, content)
        if not m:
            raise ValueError(f"unsupported term declaration in {content[:35]}")
        name, positional, fields = m.groups()
        entries = [] if fields is None else [field.strip().split(": ") for field in fields.split(",") if field.strip()]
        result.append((name, positional, entries, fields is not None))
        content = content[m.end():]
    return result


def edge_match(fields):
    edges = "ISet::empty()"
    for field in fields:
        edges += ".insert(Vertex::Term(" + field + "))"
    return edges


def generate(sources):
    term, sig, cert = (sources[name] for name in BLOBS)
    enum = unique(term, r"^(pub enum Term \{.*?^\})").replace("#[default]", "")
    kind = unique(sig, r"^(pub enum DeclarationKind \{.*?^\})").replace("#[default]", "")
    decl = unique(sig, r"^(pub struct Declaration \{.*?^\})")
    layout = unique(term, r"^term_layout! \{(.*?)^\}")
    layouts = {name: [field.strip().split(":")[0] for field in fields.split(",")]
               for name, fields in re.findall(r"(\w+)\s*\{([^}]+)\}", layout)}
    macro = unique(term, r"pub\(crate\) fn subterms\(&self\) -> Subterms \{(.*?)^        \}")
    exact(macro, '$(Term::$variant { $($field),* } => slots.extend([$((*$field, $binders)),*]),)+')
    exact(macro, "Term::Dummy | Term::Variable(_) | Term::Sort(_) | Term::Two | Term::TwoZero | Term::TwoOne | Term::Empty | Term::Constant { .. } => {}")
    exact(term, "pub type TermHandle = arena::Handle<Term>;")
    exact(term, "pub(crate) fn node(&self, handle: TermHandle) -> &Term { self.terms.get(handle) }")
    exact(term, 'self.slots[..self.count].iter().map(|slot| slot.expect("one initialized term slot"))')
    exact(sig, "fn new(arena: &'arena TermArena) -> Self { Self { arena, seen: HashSet::new(), pending: Vec::new(), } }")
    exact(term, "for (handle, binders) in children { self.slots[self.count] = Some((handle, binders)); self.count += 1; }")
    maximum = int(unique(term, r"const MAX_SUBTERMS: usize = (\d+);"))
    if max(map(len, layouts.values())) > maximum:
        raise ValueError("term layout exceeds fixed iterator capacity")
    field_arms, walk_arms, cases = [], [], []
    for name, positional, fields, named in enum_cases(enum):
        bound = [key for key, ty in fields if ty == "TermHandle"]
        recognized = {key for key, _ in fields}
        if not set(layouts.get(name, [])) <= recognized:
            raise ValueError(f"unknown walked field of {name}")
        if named:
            lhs = f"Term::{name} {{ " + ", ".join(key for key, _ in fields) + ", .. }"
            variant = f"Term::{name} {{ .. }}"
        else:
            lhs = variant = f"Term::{name}" + ("(_)" if positional else "")
        reference = "ISet::empty().insert(Vertex::Decl(declaration))" if name == "Constant" else edge_match(bound)
        found = "ISet::empty().insert(Vertex::Decl(declaration))" if name == "Constant" else edge_match(layouts.get(name, []))
        field_arms.append(lhs + " => " + reference + ",")
        walk_arms.append(lhs + " => " + found + ",")
        cases.append(variant + " => {},")
    # All control and state changes inside the actual nested loops are covered by
    # these exact blocks. The set view forgets stack order but permits duplicates.
    collect = unique(sig, r"fn collect\(&mut self, term: TermHandle, out: &mut BTreeSet<u32>\) \{(.*?)^    \}")
    whole_body(collect, """self.pending.push(term); while let Some(term) = self.pending.pop() {
      if !self.seen.insert(term) { continue; } let node = self.arena.node(term);
      if let Term::Constant { declaration, .. } = node { out.insert(*declaration); }
      else { self.pending.extend(node.subterms().iter().rev().map(|(child, _)| child)); } }""")
    outer = unique(sig, r"fn closure_over\(.*?\) -> BTreeSet<u32> \{(.*?)^\}")
    flush = unique(outer, r"(worklist\.extend\(referenced\);|drop\(referenced\);)")
    body = unique(outer, r"(?:^|\n)(        if let Some\(body\) = declaration\.body \{\s*references\.collect\(body, &mut referenced\);\s*\})?\s*" + re.escape(flush))
    schedule = "let e = ISet::empty().insert(Vertex::Term(d.ty)); "
    schedule += ("match d.body { Some(b) => e.insert(Vertex::Term(b)), None => e }" if body else "e")
    whole_body(outer, """let mut assumptions = BTreeSet::new(); let mut visited = BTreeSet::new();
       let mut worklist: Vec<u32> = seeds.into_iter().collect(); while let Some(index) = worklist.pop() {
       if !visited.insert(index) {continue;} let Some(declaration) = signature.get(index) else {continue;};
       if declaration.is_assumption() {assumptions.insert(index);} let mut referenced = BTreeSet::new();
       references.collect(declaration.ty, &mut referenced);""" + body + flush + " } assumptions")
    exact(sig, "self.declarations.get(usize::try_from(index).ok()?)")
    exact(sig, """let mut references = TermReferenceWalk::new(arena); let mut seeds = BTreeSet::new();
       for &term in terms { references.collect(term, &mut seeds); } closure_over(&mut references, signature, seeds)""")
    roots = unique(cert, r"let roots: Vec<TermHandle> = certificate\s*\.context\s*\.iter\(\)\s*\.copied\(\)\s*\.chain\(\[([^\]]*)\]\)\s*\.collect\(\);")
    fields = [s.strip() for s in roots.split(",")]
    if not set(fields) <= {"certificate.term", "certificate.expected"}:
        raise ValueError("unrecognized certificate root")
    root_set = "from_context" + "".join(".insert(" + s.split(".")[1] + ")" for s in fields)
    exact(cert, """let roots: Vec<TermHandle> = certificate.context.iter().copied()
         .chain([""" + roots + """]).collect(); judgment_assumption_closure(arena, &signature, &roots)""")
    classification = unique(sig, r"pub fn is_assumption\(&self\) -> bool (\{.*?^    \})")
    replacements = {"TERM": enum, "KIND": kind, "DECL": decl, "FIELD_ARMS": "\n".join(field_arms),
        "WALK_ARMS": "\n".join(walk_arms), "CASES": "\n".join(cases),
        "DECL_EDGES": schedule, "IS_ASSUMPTION": classification, "QUEUE_CASES": "\n".join(cases),
        "ROOT_SET": root_set, "FLUSH": "q.worklist.union(q.referenced)" if flush.startswith("worklist.") else "q.worklist"}
    code = (HERE / "traversal.rs.in").read_text(encoding="utf-8")
    for tag, val in replacements.items():
        if code.count("@@" + tag + "@@") != 1:
            raise ValueError(f"bad template tag {tag}")
        code = code.replace("@@" + tag + "@@", val)
    return code


def default_verus():
    candidate = HERE.parent / "levels/target/verus-release/verus-x86-win/verus.exe"
    return os.environ.get("VERUS") or (str(candidate) if candidate.exists() else "verus")


def check(verus, out, compiler=None):
    version = subprocess.check_output([verus, "--version"], text=True)
    if f"Version: {VERUS}" not in (line.strip() for line in version.splitlines()):
        raise ValueError(f"expected Verus {VERUS}")
    out.mkdir(parents=True, exist_ok=True)
    src = read_sources(compiler if compiler is not None else ROOT / ".omega")
    def run(label, source, expected_failure=None):
        code = generate(source)
        path = out / (label + ".rs")
        path.write_text(code, encoding="utf-8")
        p = subprocess.run([verus, "--crate-type=lib", path], capture_output=True, text=True)
        report = p.stdout + p.stderr
        (out / (label + ".log")).write_text(report, encoding="utf-8")
        if expected_failure is None and (p.returncode or "verification results:: 20 verified, 0 errors" not in p.stdout.splitlines()):
            raise RuntimeError(report)
        if expected_failure is not None and (
            p.returncode == 0 or "verification results:: 19 verified, 1 errors" not in p.stdout.splitlines()
            or expected_failure not in report
            or ("assertion failed" not in report and "postcondition not satisfied" not in report)
        ):
            raise RuntimeError(f"wrong result for changed source:\n{report}")
        print(label, next(line for line in report.splitlines() if line.startswith("verification results::")), flush=True)
    run("closure_rust", src)
    no_body = dict(src)
    no_body["signature.rs"] = re.sub(r"        if let Some\(body\) = declaration\.body \{\s*references\.collect\(body, &mut referenced\);\s*\}\n", "", src["signature.rs"], count=1)
    run("missing_definition_body", no_body, "assert(traversed_declaration(d) =~= formation_edges(d))")
    no_child = dict(src)
    no_child["term.rs"] = src["term.rs"].replace("Id { ty: 0, left: 0, right: 0 }", "Id { ty: 0, left: 0 }")
    run("missing_identity_endpoint", no_child, "ensures walked_edges(t) =~= field_edges(t)")
    no_flush = dict(src)
    no_flush["signature.rs"] = src["signature.rs"].replace("worklist.extend(referenced);", "drop(referenced);")
    run("missing_collected_declarations", no_flush, "assert(project(flushed(q)).pending =~= project(q).pending)")
    no_expected = dict(src)
    before, closure = src["certificate.rs"].split("pub fn certificate_assumption_closure(", 1)
    no_expected["certificate.rs"] = before + "pub fn certificate_assumption_closure(" + closure.replace(
        ".chain([certificate.term, certificate.expected])", ".chain([certificate.term])", 1)
    run("missing_expected_type", no_expected, "assert(project(start).pending =~= roots)")
    wrong_kind = dict(src)
    wrong_kind["signature.rs"] = src["signature.rs"].replace(
        "self.body.is_none() && matches!(self.kind, DeclarationKind::Ordinary)", "self.body.is_none()")
    run("native_formations_as_grants", wrong_kind, "ensures r == opaque_ordinal(*self)")


if __name__ == "__main__":
    check(default_verus(), ROOT / ".out/closure-refinement")
