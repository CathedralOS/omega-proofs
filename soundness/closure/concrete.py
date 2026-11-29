"""Attach the executable closure directly to the receiver's decoded arena and certificate."""
from pathlib import Path
import re

from soundness.closure.check_loops import loops
from soundness.closure.check_rust import enum_cases, generate, read_sources, unique
from soundness.levels.check_rust import replace_once
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def _events_on_receiver_handles(sources):
    original = generate(sources)
    start = original.index("#[derive(PartialEq, Eq)]\nenum Vertex")
    event = original[start:original.rindex("}")]
    # Term fields are the receiver's authentic Handle. Its signature and
    # certificate already use the pair of fields (index,generation).
    split = event.index("proof fn term_correspondence")
    return (re.sub(r"Vertex::Term\((\w+)\)", r"Vertex::Term(super::pair(\1))", event[:split])
            + event[split:]).replace("h.arena_index", "h.0")


def _loops_on_receiver_arena(sources):
    loop = loops(sources)
    loop = loop[loop.index("spec fn members"):loop.rindex("}")]
    start = loop.index("struct ReadArena")
    end = loop.index("spec fn collect_view")
    loop = loop[:start] + loop[end:]
    loop = loop.replace("ReadArena", "TermArena").replace("self.arena.node(term)", "live_row(self.arena,term)")
    loop = re.sub(r"(old\(references\)\.arena|old\(self\)\.arena|references\.arena|self\.arena|(?<!\.)arena)\.rows@",
                  r"arena_rows(\1)", loop)
    loop = loop.replace("assumptions:Members<u32>", "assumptions:BTreeSet<u32>").replace(
        "result:Members<u32>", "result:BTreeSet<u32>")
    loop = loop.replace("let mut assumptions=Members::new();", "let mut assumptions=BTreeSet::<u32>::new();")
    loop = loop.replace("assumptions.entries@", "ordinals(&assumptions)").replace(
        "result.entries@.contains(i)", "result@.contains(i)")
    loop = loop.replace("#[trigger] ordinals(&assumptions).contains(i)", "#[trigger] assumptions@.contains(i)")
    loop = replace_once(loop, "if declaration.is_assumption() {assumptions.insert(index);}",
                        "let ghost before_grants=ordinals(&assumptions);\n"
                        "        if declaration.is_assumption() {assumptions.insert(index); "
                        "assert(ordinals(&assumptions) =~= before_grants.insert(index));}")
    # The receiver and its exact-difference check operate on this same BTreeSet.
    start = loop.index("fn closure_over")
    loop = loop[:start] + loop[start:].replace("ensures ({", "ensures btree_set_wf(&assumptions), ({", 1)
    loop = replace_once(loop, "invariant u32::MAX<=usize::MAX,references.arena",
                        "invariant btree_set_wf(&assumptions),u32::MAX<=usize::MAX,references.arena")
    start = loop.index("fn judgment_assumption_closure")
    loop = loop[:start] + loop[start:].replace("ensures ({", "ensures btree_set_wf(&result), ({")
    start = loop.index("#[verifier::external_body]\nfn push_ordinals")
    end = loop.index("spec fn collect_view", start)
    loop = loop[:start] + (HERE / "ordinals.rs.in").read_text(encoding="utf8") + "\n" + loop[end:]
    loop = loop.replace("Members<u32>", "Ordinals")
    for name in ("visited", "referenced", "seeds"):
        loop = replace_once(loop, f"let mut {name}=Members::new();", f"let mut {name}=Ordinals::new();")
    entries = loop.index("spec fn collect_view")
    loop = loop[:entries] + re.sub(r"(old\(out\)|final\(out\)|out|seeds|visited|referenced)\.entries@", r"\1.values()", loop[entries:])
    loop = replace_once(loop, "requires well_formed_graph(g),", "requires old(out).valid(),well_formed_graph(g),")
    loop = replace_once(loop, "ensures final(self).arena==", "ensures final(out).valid(),final(self).arena==")
    loop = replace_once(loop, "invariant well_formed_graph(g),", "invariant out.valid(),well_formed_graph(g),")
    loop = replace_once(loop, "requires u32::MAX<=usize::MAX,old(references)", "requires seeds.valid(),u32::MAX<=usize::MAX,old(references)")
    loop = replace_once(loop, "invariant btree_set_wf(&assumptions),", "invariant visited.valid(),btree_set_wf(&assumptions),")
    loop = replace_once(loop, "invariant i<=terms.len(),", "invariant seeds.valid(),i<=terms.len(),")
    start = loop.index("#[verifier::reject_recursive_types(T)]")
    end = loop.index("struct Ordinals", start)
    handles = (HERE.parent / "arena/physical_keys.rs.in").read_text(encoding="utf8")
    seen = (HERE / "seen.rs.in").read_text(encoding="utf8")
    loop = loop[:start] + handles + seen + "\n" + loop[end:]
    loop = replace_once(loop, "seen:Members<TermHandle>", "seen:Seen")
    loop = replace_once(loop, "seen:Members::new()", "seen:Seen::new()")
    loop = replace_once(loop, "requires old(out).valid(),", "requires old(self).seen.valid(),old(out).valid(),")
    loop = replace_once(loop, "ensures final(out).valid(),", "ensures final(self).seen.valid(),final(out).valid(),")
    loop = replace_once(loop, "invariant out.valid(),", "invariant self.seen.valid(),out.valid(),")
    loop = replace_once(loop, "requires seeds.valid(),", "requires old(references).seen.valid(),seeds.valid(),")
    loop = replace_once(loop, "invariant visited.valid(),", "invariant references.seen.valid(),visited.valid(),")
    loop = replace_once(loop, "invariant seeds.valid(),", "invariant references.seen.valid(),seeds.valid(),")
    return loop.replace("broadcast use {vstd::seq::group_seq_axioms,vstd::seq_lib::group_seq_properties};",
                        "broadcast use {vstd::seq::group_seq_axioms,vstd::seq_lib::group_seq_properties,vstd::std_specs::btree::group_btree_axioms};")


def _row_cases(sources):
    decl = unique(sources["term.rs"], r"^(pub enum Term \{.*?^\})").replace("#[default]", "")
    arms = []
    for name, position, fields, named in enum_cases(decl):
        children = [field for field, ty in fields if ty == "TermHandle"]
        variant = "Term::" + name
        if named:
            variant += "{" + "".join(k + "," for k in children) + "..}"
        elif position:
            variant += "(_)"
        assertions = "".join(f"if v==Vertex::Term(super::pair({field})) {{assert(super::edges(&row)[{k}].0=={field});}}"
                             for k, field in enumerate(children))
        arms.append(f"{variant}=>{{{assertions}}},")
    return "\n".join(arms)


def attach(source, compiler):
    sources = read_sources(compiler)
    event = _events_on_receiver_handles(sources)
    loop = _loops_on_receiver_arena(sources)
    bridge = replace_once((HERE / "concrete.rs.in").read_text(encoding="utf8"), "@@ROW_CASES@@", _row_cases(sources))
    module = ("mod grant_walk {\nuse super::*;\nuse vstd::prelude::*;\nverus! {\n"
              "type TermHandle=H;\n" + event + "\n" + loop + "\n" + bridge + "\n}\n}\n")
    source = replace_once(source, "uninterp spec fn dependencies(j:Judgment)->Set<u32>;",
                          "spec fn dependencies(j:Judgment)->Set<u32> {grant_walk::dependencies(j)}")
    old = """#[verifier::external_body]
fn certificate_assumption_closure(a:&TermArena,c:&Certificate)->(r:BTreeSet<u32>)
    ensures btree_set_wf(&r), r@==dependencies(judgment(*a,*c))
{unimplemented!()}"""
    source = replace_once(source, old, """fn certificate_assumption_closure(a:&TermArena,c:&Certificate)->(r:BTreeSet<u32>)
    requires fields_in(c,syntax_set(&a.terms)),u32::MAX<usize::MAX,
    ensures btree_set_wf(&r), r@==dependencies(judgment(*a,*c))
{ grant_walk::certificate(a,c) }""")
    source = replace_once(source, "requires btree_set_wf(granted_assumptions)\n",
                          "requires btree_set_wf(granted_assumptions),u32::MAX<usize::MAX,fields_in(&decoded.certificate,syntax_set(&decoded.arena.terms)),\n")
    source = replace_once(source, "proof {keep_certificate(&before,&decoded.arena.terms,&decoded.certificate);}",
                          "proof {keep_certificate(&before,&decoded.arena.terms,&decoded.certificate); "
                          "grant_walk::keep_fields(&before,&decoded.arena.terms,&decoded.certificate);}")
    return source + "\n" + module


def check(verus, compiler, source, out):
    code = attach(source, compiler)
    verify_case(verus, out, "grant_receiver", code)
    check_controls(verus, code, out)


def check_controls(verus, code, out):
    controls = (
        ("enqueue_wrong_ordinal", "out.push(*item);", "out.push(0);",
         "assert(members(out@).union(members(rest.unref())) =~= goal)", "push_ordinals"),
        ("omit_tree_goal", "j.term==t || j.expected==t || j.context.contains(t)",
         "j.term==t || j.context.contains(t)", "ensures root(judgment(*a,*c),s)==", "roots_correspond"),
        ("omit_tree_definition", "j.signature[i as int].ty==t || j.signature[i as int].body==Some(t)",
         "j.signature[i as int].ty==t", "ensures next(judgment(*a,*c),meaning(a,v),meaning(a,w))", "edge_forward"),
        ("use_witness_for_grant_goal", "certificate_assumptions(a,&c.signature,&c.context,c.term,c.expected)",
         "certificate_assumptions(a,&c.signature,&c.context,c.term,c.term)",
         "result@.contains(i)==dependencies(judgment(*a,*c)).contains(i)", "certificate"),
    )
    for name, old, new, failure, function in controls:
        verify_case(verus, out, name, replace_once(code, old, new), failure, module="grant_walk", function=function)
