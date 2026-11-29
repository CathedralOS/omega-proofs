import re
import subprocess
from pathlib import Path

from soundness.batch.check import reviewed
from soundness.certificate.check import annotated as single_entry
from soundness.importing.formation import compose as with_formation
from soundness.importing.receiver import compose as with_receiver
from soundness.levels.check_rust import replace_once, unique_match
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def term_code(raw):
    body = unique_match(
        raw, r"        fn term\(\n.*?Result<TermHandle, CoreError> \{(.*?)^        \}"
    )
    flat = " ".join(body.split())
    if (
        flat.count(
            "let node = source .try_node(original) .cloned() .ok_or(CoreError::DummyTerm)?;"
        )
        != 1
    ):
        raise ValueError("Review the checked source-arena lookup")
    code = (HERE / "term.rs.in").read_text(encoding="utf-8")
    expressions = [
        (
            r"let mut pending = (vec!\[Pending::Enter\(\w+\)\]);",
            "vec![Pending::Enter(handle)]",
        ),
        (r"while let Some\(work\) = (pending\.pop\(\))", "pending.pop()"),
        (r"if let Some\(term\) = (local.get\(&\w+\))", "local.get(&original)"),
        (r"(local.insert\(\w+, None\));", "local.insert(original,None)"),
        (
            r"for \(child, _\) in slots.iter\(\).rev\(\) \{ (pending.push\(Pending::Enter\(\w+\)\));",
            "pending.push(Pending::Enter(child))",
        ),
        (
            r"children\[index\] = local \.get\(&(\w+)\) \.copied\(\) \.flatten\(\)",
            "local.get(&child)",
        ),
        (
            r"local.insert\((\w+), Some\(term\)\);",
            "local.insert(original,Some(result))",
        ),
        (r"Ok\(local \.get\(&(\w+)\) \.copied\(\) \.flatten\(\)", "local.get(&handle)"),
    ]
    for pattern, initial in expressions:
        value = re.sub(r"\s+", "", unique_match(flat, pattern))
        if initial in ("local.get(&child)", "local.get(&handle)"):
            value = f"local.get(&{value})"
        elif initial.startswith("local.insert(original,Some"):
            value = f"local.insert({value},Some(result))"
        code = replace_once(code, initial, value)
    # The iterator, entry combinator and source snapshot become their direct
    # indexed/branch representations. A changed combinator requires review.
    anchors = [
        "term.ok_or(CoreError::DummyTerm)?; continue;",
        "let term = node.with_children(&children[..slots.len()]);",
        ".entry(term.clone()) .or_insert_with(|| self.arena.insert(term))",
        "for (index, (child, _)) in slots.iter().enumerate()",
        "pending.push(Pending::Finish { original, node });",
    ]
    if any(flat.count(text) != 1 for text in anchors):
        raise ValueError("Review the changed import traversal")
    return code


def certificate_code(raw, signature, base):
    body = unique_match(
        raw,
        r"fn certificate\(.*?Result<MathematicalCertificate, CoreError> \{(.*?)^        \}",
    )
    actual = " ".join(body.split())
    # These two iter().map().collect() calls visit every row in order and
    # propagate the first error. The option mapping preserves absent bodies.
    pattern = (
        r"let mut local = HashMap::new\(\); Ok\(MathematicalCertificate \{ signature: certificate "
        r"\.signature \.iter\(\) \.map\(\|declaration\| \{ Ok\(Declaration \{ level_arity: ([\w.]+), "
        r"ty: self.term\(source, ([\w.]+), &mut local\)\?, body: declaration \.body "
        r"\.map\(\|body\| self.term\(source, ([\w.]+), &mut local\)\) \.transpose\(\)\?, "
        r"kind: (declaration.kind).clone\(\), \}\) \}\) \.collect::<Result<_, CoreError>>\(\)\?, "
        r"level_arity: ([\w.]+), context: certificate \.context \.iter\(\) "
        r"\.map\(\|&term\| self.term\(source, ([\w.]+), &mut local\)\) \.collect::<Result<_, CoreError>>\(\)\?, "
        r"term: self.term\(source, ([\w.]+), &mut local\)\?, expected: self.term\(source, ([\w.]+), &mut local\)\?, \}\)"
    )
    m = re.fullmatch(pattern, actual)
    if not m:
        raise ValueError("Review the shape or traversal order of certificate import")
    template = (HERE / "certificate.rs.in").read_text(encoding="utf-8")
    for key, expr in zip(
        (
            "DECL_ARITY",
            "TY",
            "BODY",
            "DECL_KIND",
            "ARITY",
            "BINDING",
            "PROOF",
            "EXPECTED",
        ),
        m.groups(),
    ):
        expr = expr.replace("certificate.", "c.").replace("declaration.", "d.")
        expr = {"body": "b", "term": "binding"}.get(expr, expr)
        template = replace_once(template, "@@" + key + "@@", expr)
    kind = unique_match(signature, r"(pub enum DeclarationKind \{.*?^\})").replace(
        "    #[default]\n", ""
    )
    decl = unique_match(signature, r"(pub struct Declaration \{.*?^\})")
    return (
        base
        + "\n"
        + replace_once(replace_once(template, "@@KIND@@", kind), "@@DECL@@", decl)
    )


def composed_entry(compiler, code):
    # Reuse the preceding single-certificate proof, replacing its abstract
    # sharing operation with the source-bound import. Signature rows now carry
    # the arity, declaration kind, type and optional definition separately.
    frame = single_entry(compiler)
    start = frame.index("uninterp spec fn formed_signature(")
    structs = frame.index("struct MathematicalCertificate {", start)
    context = frame.index("struct Context {", structs)
    abstract_share = frame.index("mod batch {", context)
    signature = frame.index(
        "#[verifier::external_body]\nfn check_signature(", abstract_share
    )
    entry = frame.index("fn verify_mathematical_certificate(", signature)
    body = frame.index("    // Keep shared syntax", entry)
    frame = (
        frame[start:structs]
        + frame[context:abstract_share]
        + frame[signature:entry]
        + """
fn verify_mathematical_certificate(arena:&mut TermArena,certificate:&Certificate,budget:&mut Budget)->(r:Result<(),CoreError>)
    requires initial_meanings(old(arena).initial),u32::MAX<usize::MAX,obeys_key_model::<H>(),syntax_key_laws(),
    ensures r.is_ok() ==> {
        let j=view(certificate,|h:H|foreign(old(arena).initial,h));
        &&& formed_signature(j.signature)
        &&& formed_context(j.signature,j.arity,j.context)
        &&& derives(j.signature,j.arity,j.context,j.term,j.expected)
    },
{
"""
        + frame[body:]
    )
    frame = frame.replace("sig: Seq<int>", "sig: Seq<DeclView>").replace(
        "sig: Ghost<Seq<int>>", "sig: Ghost<Seq<DeclView>>"
    )
    frame = frame.replace(
        "declarations: Ghost<Seq<int>>", "declarations: Ghost<Seq<DeclView>>"
    )
    frame = replace_once(
        frame, "struct TermArena {}", "struct TermArena { initial:u64 }"
    )
    frame = replace_once(
        frame, "#[derive(Debug)]\nstruct CoreError {}", "type CoreError=();"
    )
    frame = replace_once(frame, "sig: &Vec<Handle>", "sig: &Vec<Declaration>")
    frame = frame.replace("meanings(sig@)", "signature_meanings(sig@)")
    frame = frame.replace(
        "meanings(certificate.signature@)", "signature_meanings(certificate.signature@)"
    )
    frame = replace_once(
        frame,
        "batch::share_certificate_in_place(arena, certificate)?",
        "share(arena.initial, certificate)?",
    )
    prefix = """verus! {
type Handle=H;
spec fn meaning(h:H)->int {dest(h)}
spec fn meanings(xs:Seq<H>)->Seq<int> {xs.map_values(|h:H|dest(h))}
spec fn signature_meanings(ds:Seq<Declaration>)->Seq<DeclView> {
    ds.map_values(|d:Declaration|declaration(d,|h:H|dest(h)))
}
"""
    return code + "\n" + prefix + frame


def share_code(raw):
    body = unique_match(
        raw,
        r"fn share_certificate_in_place\(.*?Result<MathematicalCertificate, CoreError> \{(.*?)^    \}",
    )
    # The postorder and canonical-table adapters check the two intervening loops.
    # Check the complete root iterator and remapping tail, including assignments.
    head, rest = body.split("let mut visited =", 1)
    _, tail = rest.split("let shared = |handle: TermHandle|", 1)

    def words(text):
        return re.findall(r"\w+|[^\w\s]", re.sub(r"//[^\n]*", "", text))

    def bind(actual, pattern, fields):
        a, p = words(actual), words(pattern)
        if len(a) != len(p):
            raise ValueError("Unreviewed certificate sharing statements")
        values = {}
        for token, expected in zip(a, p, strict=True):
            if expected in fields and token in fields[expected]:
                values[expected] = fields[expected][token]
            elif token != expected:
                raise ValueError("Unreviewed certificate sharing operand: " + token)
        return values

    roots = bind(
        head,
        """let mut pending: Vec<_> = certificate.signature.iter()
        .flat_map(|declaration| std::iter::once(declaration.ROOT_TY).chain(declaration.ROOT_BODY))
        .chain(certificate.context.iter().copied()).chain([certificate.ROOT_LEFT, certificate.ROOT_RIGHT])
        .map(|root| (root, false)).collect();""",
        {
            "ROOT_TY": {"ty": "d.ty"},
            "ROOT_BODY": {"body": "d.body"},
            "ROOT_LEFT": {"term": "c.term", "expected": "c.expected"},
            "ROOT_RIGHT": {"term": "c.term", "expected": "c.expected"},
        },
    )
    mapping = bind(
        tail,
        """canonical[handle.arena_index() as usize];
        let mut certificate = certificate.clone();
        for declaration in &mut certificate.signature {
            declaration.ty = shared(declaration.MAP_TY);
            declaration.body = declaration.body.map(shared);
        }
        for binding in &mut certificate.context { *binding = shared(*binding); }
        certificate.term = shared(certificate.MAP_PROOF);
        certificate.expected = shared(certificate.MAP_EXPECTED);
        Ok(certificate)""",
        {
            "MAP_TY": {"ty": "d.ty"},
            "MAP_PROOF": {"term": "c.term", "expected": "c.expected"},
            "MAP_EXPECTED": {"expected": "c.expected"},
        },
    )
    code = (HERE / "share.rs.in").read_text(encoding="utf-8")
    for key, value in (
        roots | mapping | {"MAP_BINDING": "binding", "MAP_BODY": "b"}
    ).items():
        code = replace_once(code, "@@" + key + "@@", value)
    return code


def import_code(raw, signature):
    from soundness.importing.canonical import canonical_code
    from soundness.importing.postorder import postorder_code

    return "\n".join(
        (
            certificate_code(raw, signature, term_code(raw)),
            postorder_code(raw),
            canonical_code(raw),
            share_code(raw),
        )
    )


def checked_receiver(compiler, source):
    return with_formation(
        source["signature.rs"],
        with_receiver(
            compiler,
            composed_entry(
                compiler, import_code(source["certificate.rs"], source["signature.rs"])
            ),
        ),
    )


def check(verus, compiler, out):
    source = reviewed(compiler)
    raw = source["certificate.rs"]

    def build(text):
        return import_code(text, source["signature.rs"])

    code = checked_receiver(compiler, source)
    code += "\n" + (HERE / "requested.rs.in").read_text(encoding="utf-8")
    verify_case(verus, out, "certificate_import", code)
    verify_case(
        verus,
        out,
        "key_ambiguous",
        replace_once(
            code,
            "key@==encode(wanted),forall|j:Judgment| #[trigger] encode(j)==key@ ==> j==wanted,",
            "key@==encode(wanted),",
        ),
        "precondition not satisfied",
    )
    for name, before, after in (
        (
            "drop_constructor_payload",
            "(n.tag.clone(),children)",
            "(Vec::new(),children)",
        ),
        ("repeat_first_child", "children.push(kids[i]);", "children.push(kids[0]);"),
    ):
        verify_case(
            verus,
            out,
            name,
            replace_once(code, before, after),
            "postcondition not satisfied"
            if name == "drop_constructor_payload"
            else "assertion failed",
        )
    from soundness.importing.arena_order import check_arena_order
    from soundness.importing.canonical import (
        canonical_code,
        canonical_mutants,
        source_controls,
    )
    from soundness.importing.canonical_store import check_store
    from soundness.importing.concrete_pass import check_pass
    from soundness.importing.postorder import check_postorder

    check_arena_order(verus, compiler, out / "concrete-arena")
    stored = check_store(verus, compiler, raw, out / "concrete-store")
    check_pass(verus, compiler, source, stored, out / "concrete-receiver")
    source_controls(raw)
    base = certificate_code(raw, source["signature.rs"], term_code(raw))
    check_postorder(verus, out, raw, lambda fragment: base + "\n" + fragment)
    full = build(raw)
    for label, mutant, error in canonical_mutants(raw):
        verify_case(
            verus, out, label, replace_once(full, canonical_code(raw), mutant), error
        )

    controls = [
        (
            "read_proof_as_expected",
            "expected: self.term(source, certificate.expected,",
            "expected: self.term(source, certificate.term,",
            "postcondition not satisfied",
        ),
        (
            "replace_declaration_body",
            ".map(|body| self.term(source, body,",
            ".map(|body| self.term(source, declaration.ty,",
            "invariant not satisfied",
        ),
        (
            "lose_universe_arity",
            "level_arity: certificate.level_arity,\n                context: certificate",
            "level_arity: 0,\n                context: certificate",
            "postcondition not satisfied",
        ),
        (
            "import_parent_as_child",
            "pending.push(Pending::Enter(child));",
            "pending.push(Pending::Enter(original));",
            "invariant not satisfied",
        ),
        (
            "rebuild_from_parent",
            "children[index] = local\n                                .get(&child)",
            "children[index] = local\n                                .get(&original)",
            "precondition not satisfied",
        ),
        (
            "omit_witness_root",
            ".chain(certificate.context.iter().copied())\n            .chain([certificate.term, certificate.expected])",
            ".chain(certificate.context.iter().copied())\n            .chain([certificate.expected, certificate.expected])",
            "postcondition not satisfied",
        ),
        (
            "remap_proof_from_expected",
            "certificate.term = shared(certificate.term);",
            "certificate.term = shared(certificate.expected);",
            "postcondition not satisfied",
        ),
    ]
    for name, old, new, diagnostic in controls:
        verify_case(verus, out, name, build(replace_once(raw, old, new)), diagnostic)

    # The public Rust path checks both sharing results and its pre-allocation refusals.
    group = "certificate::batch::tests::single_"
    result = subprocess.run(
        ["mbx", "test", "--locked", "-p", "mathematical-kernel", "--lib", group],
        cwd=compiler,
        check=False,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
    )
    log = result.stdout + result.stderr
    (out / "public-import.log").write_text(log, encoding="utf-8")
    expected = (
        "and_batch_share_repeated_closed_applications",
        "failure_terms_stay_in_the_callers_arena",
        "import_refuses_handles_born_during_its_own_copy",
        "import_refuses_a_source_cycle",
    )
    if result.returncode or any(
        "test " + group + case + " ... ok" not in log for case in expected
    ):
        raise RuntimeError(log)
    print(
        "Verified import through the original caller request and four public Omega sharing cases.",
        flush=True,
    )
