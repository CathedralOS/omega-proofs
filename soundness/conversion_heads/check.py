"""Verify direct head comparisons inside Omega's public conversion entry."""
import argparse
from pathlib import Path
import re
import subprocess

from soundness.conversion.check import ROOT, VERUS, generate as entry, read, replace, one
from soundness.levels.check_equality import equality_source
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def head_arms(typing):
    body = one(typing, r"fn enter_heads<'a>\(.*?Ok\(match \(arena.get\(left\), arena.get\(right\)\) \{\n(.*?)^            \}\)")
    starts = list(re.finditer(r"^                (?=\(|_ =>)", body, re.M))
    arms = []
    guards = []
    each = None
    for i, start in enumerate(starts):
        arm = body[start.start():starts[i+1].start() if i+1<len(starts) else len(body)].strip()
        pattern, action = arm.split("=>", 1)
        pattern = pattern.strip().replace("Term::", "HeadTerm::")
        if action.strip().startswith("Step::Complete("):
            action = action.strip().rstrip(",")
            if "levels_equal" in action:
                at = r"ll\s*\.iter\(\)\s*\.zip\(&rl\)\s*\.all\(\|\(left, right\)\| (levels_equal\(\w+, \w+\))\)"
                each = one(action, at).replace(")", ", val)")
                action = re.sub(at, "instances(ll,rl,Ghost(p))", action)
            action = action.replace("sorts_equal(&left, &right)", "sorts_equal(left,right,Ghost(p))")
            action = action.replace("Step::Complete(", "Some(")
        else:
            if len(re.findall(r"HeadTerm::\w+", pattern))<1:
                raise ValueError(f"Expected recursive constructor patterns: {pattern}")
            # Preserve every alternative and wildcard, including the eta arms.
            pattern = re.sub(r"\{[^{}]*\}", "{..}", pattern)
            if "let ty = head(" in action:
                guard = one(action, r"let ty = head\(arena, context, shared_type, budget, retained\)\?;\s*match arena.get\(ty\) \{\s*Term::(\w+)\b")
                if len(re.findall(r"_ => Step::Complete\(false\)", action)) != 1:
                    raise ValueError("Expected an immediate false answer for a wrong shared type")
                guards.append(pattern + " => Some(Kind::" + guard + "),")
            action = "None"
        arms.append(pattern + " => " + action + ",")
    if not each or arms[-1] not in ("_ => Some(false),", "_ => Some(true),"):
        raise ValueError("Expected the ordered instance comparison and final boolean answer")
    return "\n".join(arms), each, "\n".join(guards)


def generated(src, equality):
    term=src["term.rs"]
    template=(HERE/"heads.rs.in").read_text(encoding="utf8")
    sort=one(term,r"^(pub enum Sort \{.*?^\})")
    term_enum=one(term,r"^(pub enum Term \{.*?^\})")
    term_enum=replace(term_enum, "    #[default]\n", "")
    variants=re.findall(r"^    (\w+)\s*([,({])",term_enum,re.M)
    kind_arms=[]
    for name, style in variants:
        suffix={",":"", "(":"(..)", "{":"{..}"}[style]
        kind_arms.append(f"HeadTerm::{name}{suffix}=>Kind::{name},")
    direct, each, guards=head_arms(src["typing.rs"])
    sorts=one(term,r"^pub fn sorts_equal\(left: &Sort, right: &Sort\) -> bool (\{.*?^\})")
    for key,value in (
        ("SORT",sort.replace("enum Sort","enum HeadSort")),
        ("TERM",term_enum.replace("enum Term","enum HeadTerm").replace("Sort(Sort)","Sort(HeadSort)")),
        ("KINDS",", ".join(name for name,_ in variants)),("KIND_MATCH","\n".join(kind_arms)),
        ("TAG","\n".join(kind_arms)),("GUARDS",guards),
        ("SORT_EQUAL",sorts.replace("Sort::","HeadSort::").replace("levels_equal(left, right)","levels_equal(left,right,Ghost(p))")),
        ("ARMS",direct),("EACH",each),
    ):
        template=replace(template,"@@"+key+"@@",value)
    joined=entry(src)
    joined=replace(joined,"type Level = Ghost<int>;", "type EncodedLevel = Ghost<int>;")
    joined=joined.replace("Type(Level)","Type(EncodedLevel)").replace("Strict(Level)","Strict(EncodedLevel)")
    joined=replace(joined, "enum Expr { Sort(Sort), Term(int) }",
        "enum Expr { Sort(Sort), Term(int), Variable(u32), Constant(u32,Seq<nat>), Constructor(Kind) }")
    start=joined.index("fn enter_heads(")
    end=joined.index("spec fn forwarded",start)
    joined=joined[:start]+"""fn enter_heads(arena:&mut TermArena,context:&Context,q:Query,budget:&mut Budget)->(r:Result<Step,CoreError>)
        ensures match r {
            Ok(Step::Complete(true))=>meaning(q.terms.left)==meaning(q.terms.right),
            Ok(Step::Complete(false))=>can_refuse(context,q),
            Ok(Step::Delegated(next))=>next==q && may_delegate(context,q),
            _=>true,
        }
    {
        let left=read_head(arena,q.terms.left);
        let right=read_head(arena,q.terms.right);
        match direct(&left,&right,Ghost(valuation())) {
            Some(result)=>Ok(Step::Complete(result)),None=>{
                if let Some(expected)=shared_guard(&left,&right) {
                    let ty=head(arena,context,q.shared_type,budget,q.retained)?;
                    let actual=read_head(arena,ty);
                    let matches=read_kind(&actual)==expected;
                    assert(reduced(context.scope,q.retained,q.shared_type,ty));
                    assert((kind(&head_at(ty))==expected)==matches);
                    assert(witnessed_guard(context,q,expected,matches));
                    if !matches {return Ok(Step::Complete(false));}
                }
                Ok(Step::Delegated(q))
            },
        }
    }
    """+joined[end:]
    if joined.count("Ok(Step::Complete(true))=>direct_equality(context,query),") != 2:
        raise ValueError("Expected the formed and public frame contracts")
    joined=joined.replace("Ok(Step::Complete(true))=>direct_equality(context,query),",
        """Ok(Step::Complete(true))=>direct_equality(context,query),
        Ok(Step::Complete(false))=>both_typed(context,query) && refused(context,query) &&
            (exists|s:Sort| #[trigger] sorted(context,query,s)),""")
    joined=joined.replace("Ok(Step::Delegated(next))=>forwarded(context,query,next)",
                         "Ok(Step::Delegated(next))=>may_delegate(context,next) && forwarded(context,query,next)")
    joined=joined.replace("Ok(Step::Delegated(next))=>both_typed(context,query)",
                         "Ok(Step::Delegated(next))=>may_delegate(context,next) && both_typed(context,query)")
    decision=r"return enter_heads\(\s*arena,\s*context,\s*(Query \{\s*terms: Terms \{ left, right \},\s*\.\.query\s*\}),\s*budget,\s*\);"
    next_query=one(joined,decision)
    joined=re.sub(decision,"let next="+next_query+""";
        let decision=enter_heads(arena,context,next,budget);
        proof {
            assert(forwarded(context,query,next));
            if decision matches Ok(Step::Complete(false)) {assert(refused(context,query));}
        }
        return decision;""",joined)
    return equality+"\n"+joined.rstrip()[:-1]+"\n"+template+"\n}\n"


def check(verus,compiler,out):
    if VERUS not in subprocess.check_output([verus,"--version"],text=True):
        raise ValueError("Unexpected Verus version")
    out.mkdir(parents=True,exist_ok=True)
    src=read(compiler)
    equality=equality_source(out)
    verify_case(verus,out,"conversion_heads",generated(src,equality))
    controls = (
        ("sort_kind","term.rs","pub fn sorts_equal(","(Sort::Strict(left), Sort::Strict(right))",
         "(Sort::Strict(left), Sort::Type(right))","postcondition not satisfied"),
        ("variable_index","typing.rs","fn enter_heads<","Step::Complete(left == right)",
         "Step::Complete(left == left)","postcondition not satisfied"),
        ("constant_identity","typing.rs","levels: rl,","left == right","left == left","postcondition not satisfied"),
        ("vector_length","typing.rs","fn enter_heads<","ll.len() == rl.len()",
         "ll.len() == ll.len()","precondition not satisfied"),
        ("vector_position","typing.rs","fn enter_heads<","|(left, right)| levels_equal(left, right)",
         "|(left, right)| levels_equal(left, left)","unable to prove post-condition of closure"),
        ("different_bool_heads","typing.rs","fn enter_heads<","(Term::TwoZero, Term::TwoZero)",
         "(Term::TwoZero, Term::TwoOne)","postcondition not satisfied"),
        ("eta_shared_type","typing.rs","(Term::Lambda { .. }, _) | (_, Term::Lambda { .. }) =>",
         "Term::Pi { domain, codomain }", "Term::Sigma { domain, codomain }","postcondition not satisfied"),
        ("unmatched","typing.rs","_ => unreachable!(\"one lambda is present\")",
         "                _ => Step::Complete(false),\n            })",
         "                _ => Step::Complete(true),\n            })","postcondition not satisfied"),
    )
    for label, file, anchor, before, after, diagnostic in controls:
        changed=dict(src)
        s=src[file]
        i=s.index(before,s.index(anchor))
        changed[file]=s[:i]+s[i:].replace(before,after,1)
        verify_case(verus,out,label,generated(changed,equality),diagnostic)
    case="stuck_constants_convert_at_semantically_equal_instantiations"
    result=subprocess.run(["mbx","test","--locked","-p","mathematical-kernel","--lib",case],
                          cwd=compiler,stdin=subprocess.DEVNULL,capture_output=True,encoding="utf8")
    report=result.stdout+result.stderr
    (out/(case+".log")).write_text(report,encoding="utf8")
    if result.returncode or f"::{case} ... ok" not in report or "1 passed; 0 failed" not in report:
        raise RuntimeError(report)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",default="verus")
    parser.add_argument("--out",type=Path,default=ROOT/".out/conversion-heads")
    args=parser.parse_args()
    check(args.verus,ROOT/".omega",args.out)
