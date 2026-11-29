"""Check the certificate's two worklists against finite paths through the original arena."""
from pathlib import Path
import re

from soundness.closure.check_rust import compact, exact, generate, unique
from soundness.levels.check_rust import replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def loops(sources):
    signature = sources["signature.rs"]
    exact(signature, """pub fn from_declarations(declarations: Vec<Declaration>) -> Self {
        Self { declarations: Rc::new(declarations), constructors: Rc::new(HashMap::new()),
               recursors: Rc::new(HashMap::new()), } }""")
    exact(signature, """pub fn get(&self, index: u32) -> Option<&Declaration> {
        self.declarations.get(usize::try_from(index).ok()?) }""")
    collect = unique(signature, r"fn collect\(&mut self, term: TermHandle, out: &mut BTreeSet<u32>\) \{(.*?)^    \}")
    outer = unique(signature, r"fn closure_over\(.*?\) -> BTreeSet<u32> \{(.*?)^\}")
    # Match complete bodies. Verus uses indexed iteration and the membership
    # contracts of the standard collections in place of Rust iterator adapters.
    term = re.fullmatch(
        r"(self\.pending\.push\(term\);)whileletSome\(term\)=self\.pending\.pop\(\)\{"
        r"if(!?self\.seen\.insert\(term\))\{continue;\}letnode=self\.arena\.node\(term\);"
        r"ifletTerm::Constant\{declaration,\.\.\}=node\{(out\.insert\((?:\*declaration|0)\);)\}"
        r"else\{self\.pending\.extend\(node\.subterms\(\)\.iter\(\)\.rev\(\)\.map\(\|\(child,_\)\|child\)\);\}\}",
        compact(collect),
    )
    decl = re.fullmatch(
        r"letmutassumptions=BTreeSet::new\(\);letmutvisited=BTreeSet::new\(\);"
        r"letmutworklist:Vec<u32>=seeds\.into_iter\(\)\.collect\(\);"
        r"whileletSome\(index\)=worklist\.pop\(\)\{if(!?visited\.insert\(index\))\{continue;\}"
        r"letSome\(declaration\)=signature\.get\(index\)else\{continue;\};"
        r"if(!?declaration\.is_assumption\(\))\{(assumptions\.insert\(index\);)\}"
        r"letmutreferenced=BTreeSet::new\(\);references\.collect\(declaration\.ty,&mutreferenced\);"
        r"(ifletSome\(body\)=declaration\.body\{references\.collect\(body,&mutreferenced\);\})?"
        r"(worklist\.extend\(referenced\);|drop\(referenced\);)\}assumptions",
        compact(outer),
    )
    entry = unique(signature, r"pub fn judgment_assumption_closure\(.*?\) -> BTreeSet<u32> \{(.*?)^\}")
    if compact(entry) != (
        "letmutreferences=TermReferenceWalk::new(arena);letmutseeds=BTreeSet::new();"
        "for&terminterms{references.collect(term,&mutseeds);}closure_over(&mutreferences,signature,seeds)"
    ):
        raise ValueError("Review the judgment's root iteration")
    certificate = unique(sources["certificate.rs"], r"pub fn certificate_assumption_closure\(.*?\) -> BTreeSet<u32> \{(.*?)^\}")
    roots = re.fullmatch(
        r"letsignature=Signature::from_declarations\(certificate\.signature\.clone\(\)\);"
        r"letroots:Vec<TermHandle>=certificate\.context\.iter\(\)\.copied\(\)\.chain\(\[([^\]]*)\]\)\.collect\(\);"
        r"judgment_assumption_closure\(arena,&signature,&roots\)", compact(certificate),
    )
    if not term or not decl or not roots:
        raise ValueError("Review the executable dependency traversal")
    fields = roots[1].split(",")
    if not all(field in ("certificate.term", "certificate.expected") for field in fields):
        raise ValueError("Review the certificate roots")
    ops = {
        "PUSH_TERM": term[1],
        "SEEN_TERM": term[2],
        "ADD_REFERENCE": term[3],
        "VISITED": decl[1],
        "OPAQUE": f"if {decl[2]} {{{decl[3]}}}",
        "COLLECT_BODY": (
            "if let Some(body)=declaration.body {"
            " references.collect(body,&mut referenced,Ghost(g),Ghost(roots),Ghost(frame)); }"
            if decl[4] else ""
        ),
        "FLUSH_REFERENCES": "push_ordinals(&mut worklist,referenced);" if decl[5].startswith("worklist.") else "",
        "CERTIFICATE_ROOTS": "\n    ".join(f"roots.push({f.split('.')[1]});" for f in fields),
    }
    result = (HERE / "loops.rs.in").read_text(encoding="utf8")
    for name, operation in ops.items():
        result = replace_once(result, f"@@{name}@@", operation)
    return result


def check(verus, out, sources):
    reference = generate(sources)
    verify_case(verus, out, "executable_closure", reference + loops(sources))
    controls = (
        ("constant_zero_ordinal", "signature.rs", "out.insert(*declaration);", "out.insert(0);",
         "==queue_term(g,q,rest,term)"),
        ("forget_collected_ordinals", "signature.rs", "worklist.extend(referenced);", "drop(referenced);",
         "==flushed(done)"),
        ("miss_expected_root", "certificate.rs",
         ".chain([certificate.term, certificate.expected])\n        .collect();\n    judgment_assumption_closure",
         ".chain([certificate.term])\n        .collect();\n    judgment_assumption_closure",
         "pending =~= expected_roots(context@,term,expected)"),
    )
    for name, file, old, new, error in controls:
        changed = dict(sources)
        changed[file] = replace_once(sources[file], old, new)
        verify_case(verus, out, name, reference + loops(changed), error)
