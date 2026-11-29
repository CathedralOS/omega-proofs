"""Check application continuations, substitution and declarative typing together."""
import argparse
import os
from pathlib import Path
import re
import subprocess

from soundness.application.check import BLOB, TYPING, VERSION, change, generate
from soundness.term_substitution.check import ROOT, annotated as substitution, lean_bridge
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent


def source_at_pin(compiler):
    def git(*args):
        return subprocess.check_output(["git", "-C", compiler, *args], text=True).strip()
    pin = (ROOT / "omega-revision").read_text().strip()
    if (git("rev-parse", "HEAD") != pin or git("rev-parse", pin + ":" + TYPING) != BLOB
            or git("hash-object", "--path", TYPING, TYPING) != BLOB):
        raise ValueError("Review the changed kernel application source")
    return (compiler / TYPING).read_text(encoding="utf8")


def annotated(compiler, source):
    base = substitution(compiler).rstrip()[:-1]
    selected = generate(source)
    app = selected[selected.index("#[derive(Copy,Clone)]\nenum Term"):].rstrip()[:-1]
    # The application and substitution projections read the same handles
    # through different views. Both decode into the same ordered term trees.
    app = re.sub(r"\bTermArena\b", "ApplicationArena", app)
    app = re.sub(r"\bTerm\b", "AppTerm", app)
    app = re.sub(r"(?<!\.)\bnode\(", "application_node(", app)
    app = app.replace("arena.node(", "arena.application_node(")
    begin = app.index("#[verifier::external_body]\nfn substitute(")
    end = app.index("#[derive(Copy,Clone)] struct Terms", begin)
    app = app[:begin] + app[end:]
    # Keep the two source call sites distinguishable. Each helper contains
    # that site's literal two operands and calls the verified substitution.
    calls = re.findall(r"substitute\(arena, (\w+), (\w+)\)", app)
    if len(calls) != 2:
        raise ValueError("Expected separate substitutions for pair and ordinary arguments")
    adapters = []
    for name, (body, arg) in zip(("pair_result", "ordinary_result"), calls):
        app = app.replace(f"substitute(arena, {body}, {arg})", f"{name}(codomain, argument)", 1)
        adapters.append(f"""fn {name}(codomain:TermHandle,argument:TermHandle)->(out:TermHandle)
            requires arena_shape(),obeys_key_model::<Key>(),sub_fits(meaning(codomain),0,argument),
            ensures meaning(out)==replace(meaning(codomain),0,meaning(argument)),
            {{
                assert({body}==codomain && {arg}==argument);
                substitute({body},{arg})
            }}""")
    app = change(app, "match t {AppTerm::Pi{domain,codomain}=>", """match t {
                AppTerm::Apply{function,argument}=>meaning(h)==application(meaning(function),meaning(argument)),
                AppTerm::Pair{first,second}=>meaning(h)==pair(meaning(first),meaning(second)),
                AppTerm::Pi{domain,codomain}=>""")
    app = change(app, "ensures t==application_node(h) {self.get(h)}", """ensures t==application_node(h),
        match t {AppTerm::Pair{first,second}=>meaning(h)==pair(meaning(first),meaning(second)),_=>true}
        {self.get(h)}""")
    app = change(app, "r->Ok_0 is Checked && typed(g,meaning(term),meaning(expected))",
                 "r->Ok_0 is Checked && pair_children(g,term,expected)")
    app = change(app, "value.require_checked();", """value.require_checked();
                    proof {
                        if let AppTerm::Pair{first,second}=application_node(argument) {
                            introduce_pair(context.scope,argument,first,second,domain);
                        } else {assert(false);}
                    }""")
    app = change(app, "whnf(g,t,r->Ok_0) && meaning(t)==meaning(r->Ok_0)",
                 "whnf(g,t,r->Ok_0) && convertible(g,meaning(t),meaning(r->Ok_0))")
    app = change(app, "r is Ok ==> meaning(inferred)==universe(r->Ok_0)",
                 "r is Ok ==> convertible(context.scope,meaning(inferred),universe(r->Ok_0))")
    app = change(app, "conversion_rule(context.scope)", """arena_shape(),obeys_key_model::<Key>(),
        safe_application(context.scope,f,a)""")
    app = change(app, "by_application(context.scope,f,a,r->Ok_0)",
                 """typed(context.scope,meaning(term),meaning(r->Ok_0)) &&
        exists|u:TermHandle,h:TermHandle| #[trigger] source_result(context.scope,f,a,r->Ok_0,u,h)""")
    app = change(app, "let ghost source_domain=domain;", """proof {
                    transport(context.scope,meaning(f),meaning(function_type),meaning(head));
                }
                let ghost source_domain=domain;""")
    app = change(app, "let shared_type = arena.insert", """proof {
                    transport(context.scope,meaning(domain),meaning(inferred),universe(domain_sort));
                }
                let shared_type = arena.insert""")
    app = change(app, "let value =\n                                    JudgmentValue::Inferred(ordinary_result",
                 """proof {transport(context.scope,meaning(argument),meaning(argument_type),meaning(domain));}
                let value =
                                    JudgmentValue::Inferred(ordinary_result""")
    finish = (r"assert\(inferred_child\(context.scope,f,function_type\).*?"
              r"assert\(by_application\(context.scope,f,a,out\)\);")
    app, count = re.subn(finish, """application_intro(context.scope,meaning(f),meaning(a),
                    meaning(source_domain),meaning(source_codomain));
                assert(source_result(context.scope,f,a,out,function_type,head));""", app, flags=re.S)
    if count != 2:
        raise ValueError("Expected both successful application continuations")
    model = (HERE / "calculus.rs.in").read_text(encoding="utf8")
    layout = (compiler / Path(TYPING).with_name("term.rs")).read_text(encoding="utf8")
    for tag, left, right in (("Pi", "domain", "codomain"), ("Lambda", "domain", "body"),
                             ("Apply", "function", "argument"), ("Sigma", "domain", "codomain"),
                             ("Pair", "first", "second")):
        slots = re.findall(rf"^    {tag} \{{ {left}: 0, {right}: (\d+) \}}$", layout, re.M)
        if len(slots) != 1:
            raise ValueError(f"Expected {tag} with two ordered children and an unbound first slot")
        model = change(model, "@@" + tag + "@@", slots[0])
    common = """
type Sort=u64;
uninterp spec fn inferred_child(g:u64,t:TermHandle,out:TermHandle)->bool;
uninterp spec fn whnf(g:u64,t:TermHandle,out:TermHandle)->bool;
spec fn source_result(g:u64,f:TermHandle,a:TermHandle,out:TermHandle,u:TermHandle,h:TermHandle)->bool {
    inferred_child(g,f,u) && whnf(g,u,h) && match application_node(h) {
        AppTerm::Pi{domain:d,codomain:b}=>typed(g,meaning(f),pi(meaning(d),meaning(b))) &&
            typed(g,meaning(a),meaning(d)) && meaning(out)==replace(meaning(b),0,meaning(a)), _=>false,
    }
}
spec fn safe_application(g:u64,f:TermHandle,a:TermHandle)->bool {
    forall|u:TermHandle,h:TermHandle| #[trigger] inferred_child(g,f,u) && #[trigger] whnf(g,u,h)
        ==> match application_node(h) {
            AppTerm::Pi{domain:_,codomain:b}=>sub_fits(meaning(b),0,a), _=>true,
        }
}
spec fn agrees(g:u64,left:Tree,right:Tree,shared:Tree)->bool {
    (exists|s:Sort| shared==#[trigger] universe(s)) && typed(g,right,shared)
        ==> convertible(g,left,right)
}
"""
    return "\n".join((base,common,model,*adapters,app,"}"))


def check_lean(lean, compiler, out):
    out = out.resolve()
    lean_bridge(lean, compiler, out, substitution(compiler))
    env = dict(os.environ, LEAN_PATH=str(out))
    subprocess.run([lean, "-DwarningAsError=true", "-o", "Plug.olean", "Plug.lean"],
                   cwd=out, env=env, capture_output=True, check=True)
    proof = subprocess.run([lean, "-DwarningAsError=true", HERE / "Application.lean"],
                           env=env, capture_output=True, encoding="utf8")
    report = proof.stdout + proof.stderr
    (out / "Application.log").write_text(report, encoding="utf8")
    if proof.returncode:
        raise RuntimeError(report)
    for name in ("transport", "checked_argument", "inferred_argument"):
        line = next((line for line in report.splitlines() if f"'Omega.ApplicationTyped.{name}'" in line), "")
        deps = "[propext]" if name == "transport" else "[propext, Quot.sound]"
        if not line.endswith(f"depends on axioms: {deps}"):
            raise ValueError(f"Unexpected axiom report for {name}: {line}")


def check(lean,verus,compiler,out):
    if VERSION not in subprocess.check_output([verus,"--version"],text=True):
        raise ValueError("Unexpected Verus version")
    source = source_at_pin(compiler)
    code = annotated(compiler, source)
    verify_case(verus, out, "application_typed", code)
    for label, anchor in (("pair_result", "Some(Pending::ApplyPair { argument, codomain }) =>"),
                          ("ordinary_result", "Compared::Argument {\n")):
        before = "substitute(arena, codomain, argument)"
        start = source.index(before, source.index(anchor))
        wrong = source[:start] + source[start:].replace(before, "substitute(arena, codomain, codomain)", 1)
        verify_case(verus, out, label, annotated(compiler, wrong), "assertion failed")
    controls = (
        ("ignore_comparison", "if !equal {", "if !equal && false {", "precondition not satisfied"),
        ("untyped_beta", "derives(dx,g,r.arg,r.domain) && connects(*rest", "connects(*rest", "assertion failed"),
        ("incorrect_pair_component", "derives(p.second,ctx,y,replace(p.family,0,x))",
         "derives(p.second,ctx,y,replace(p.family,0,y))", "assertion failed"),
    )
    for name, before, after, diagnostic in controls:
        verify_case(verus, out, name, change(code, before, after), diagnostic)
    check_lean(lean, compiler, out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",default="verus")
    parser.add_argument("--lean",default="lean")
    parser.add_argument("--out",type=Path,default=ROOT/".out/application-typed")
    args = parser.parse_args()
    check(args.lean,args.verus,ROOT/".omega",args.out)
