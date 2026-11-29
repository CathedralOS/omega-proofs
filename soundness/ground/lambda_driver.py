"""Verify direct applications where the production LambdaBody frame builds the function type."""

import re

from soundness.application.check import arm, change
from soundness.ground.application_driver import text
from soundness.ground.declarations import KERNEL
from soundness.ground.driver import change_in_module, matching
from soundness.receiver.example import run_example
from soundness.verus_run import verify_case


def frames(typing):
    enter = arm(typing, r"Term::Lambda \{ domain, body \}")
    enter = change(change(enter, "Operation::Infer(domain)", "domain"), "continue;", "")
    domain = arm(typing, r"Pending::LambdaDomain \{ domain, body \}")
    domain = change(
        domain,
        "inferred_sort(arena, &context, domain, inferred, budget)?;",
        "let sort=formed_sort(inferred)?;",
    )
    binding = re.search(r"context\.bindings\.push\((domain|body)\);", domain)
    if binding is None:
        raise ValueError("Review the binding stored by LambdaDomain")
    domain = change(domain, binding[0], "bindings.push(" + binding[1] + ".identity);")
    domain = change(domain, "context.bindings.len()", "bindings.len()")
    domain = change(change(domain, "Operation::Infer(body)", "body"), "break;", "")
    body = arm(typing, r"Pending::LambdaBody \{ domain, prefix \}")
    result = re.search(
        r"inferred\s*=\s*arena\.insert\(Term::Pi\s*\{\s*domain,\s*codomain:\s*(domain|inferred),\s*\}\);",
        body,
    )
    if result is None:
        raise ValueError("Review the Pi inserted by LambdaBody")
    body = change(
        body, result[0], "let result=insert_pi(s,o,domain," + result[1] + ",t);"
    ).replace("context.bindings", "bindings")
    return {"ENTER": enter, "DOMAIN": domain, "BODY": body}


def attach(code, compiler):
    start = code.index("mod application_driver {")
    stop = matching(code, code.index("{", start))
    module = code[start:stop].replace("mod application_driver", "mod lambda_driver")
    i = module.index("        Row::Complex(Extra::Apply(k))=>")
    j = module.index("\n    }\n}", i)
    module = (
        module[:i]
        + """        Row::Complex(Extra::Apply(l))=>match lower(a) {Some(t)=>super::lambda_rule(l.shape,t),_=>false},
        Row::Complex(Extra::Function(l))=>match a {Row::Complex(Extra::Pi(d,_,t))=>
            d==l.domain && super::lambda_body_type(l.shape.abstraction,t) &&
                exists|u:super::Atom|u is Universe && #[trigger] super::proves_atom(l.shape.abstraction.domain,u),_=>false},
        Row::Complex(Extra::Var(i,d))=>i==0 && a==lift(d),
        Row::Complex(Extra::Pi(..))=>false,"""
        + module[j:]
    )
    i = module.index("#[derive", module.index("spec fn backed("))
    j = module.index("// The keys are scope", i)
    module = module[:i] + text("lambda_storage.rs.in") + module[j:]
    i = module.index("fn instantiate_pi(")
    j = module.index("fn infer_leaf(", i)
    children = text("product_infer.rs.in").split("fn infer_leaf(", 1)[0]
    children = children.replace("o@.product.domain", "o@.input.domain").replace(
        "o@.product.shape.domain", "o@.input.shape.abstraction.domain"
    )
    children = children.replace("Extra::Variable", "Extra::Var").replace(
        "Extra::Product(_)", "Extra::Apply(_)|Extra::Function(_)|Extra::Pi(..)"
    )
    callee = text("lambda_infer.rs.in")
    for tag, source in frames(
        (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    ).items():
        callee = change(callee, "@@" + tag + "@@", source)
    module = module[:i] + children + callee + module[j:]
    i = module.index("fn infer_leaf(")
    j = module.index("fn focus(", i)
    leaf = module[i:j]
    leaf = (
        leaf.replace("a.call.syntax.argument", "a.shape.argument")
        .replace("a.call.argument", "a.argument")
        .replace("a.call.function", "a.function")
        .replace("a.pi.shape.domain", "a.shape.abstraction.domain")
    )
    i0 = leaf.index("        if !special(")
    j0 = leaf.index("        assert(a==", i0)
    leaf = leaf[:i0] + leaf[j0:]
    leaf = change(
        leaf,
        "let ft=infer_callee(s,o,a,current,sig,cache,pending)?;",
        "let ft=infer_function(s,o,a,current,cache,pending,bindings)?;",
    )
    leaf = change(
        leaf,
        "let normalized=normal(ft)?;",
        """let Row::Complex(Extra::Pi(dom,cod,result_type))=ft.row else {unreachable!()};
    proof {saved(s,o@);pi_at(s,o@,ft,dom,cod,result_type);}
    let normalized=normal(ft)?;""",
    )
    leaf = change(
        leaf,
        "let inferred=cached_atom(s,o,current,cache,pending)?;",
        """let ghost after_function=world(s,o@);
    let result=cached_atom(s,o,current,cache,pending);
    proof {transitive(before,after_function,world(s,o@));}let inferred=result?;""",
    )
    leaf = change(
        leaf,
        "let r=substitute_fiber(s,o,a,codomain,argument);",
        """let result_id=substitute_literal(s,codomain,argument,result_type);
    let r=Handle{identity:result_id,row:literal(result_type)};proof {literal_backed(s,o@,codomain,result_type);}""",
    )
    # Both remapping operations leave an atomic nonvariable leaf unchanged.
    # The source check verifies the identical shortcut and fallthrough.
    module = module[:i] + leaf + module[j:]
    module = change(
        module,
        "// A Pi is already a weak-head normal form; its physical child handles\n    // are the annotation returned by the declaration lookup above.",
        "// The LambdaBody frame inserted this Pi. Normalize its returned handle and read both children.",
    )
    module = module.replace("Extra::Pi(_)", "Extra::Pi(..)")
    module = change(
        module,
        "enum Pending {",
        "enum Pending {\n    LambdaDomain{domain:Handle,body:Handle},LambdaBody{domain:Handle,prefix:usize},",
    )
    i = module.index("pub(super) fn check(")
    module = (
        module[:i]
        + """pub(super) fn check(s:&mut Storage,l:super::LambdaInput,goal:super::H,expected:super::Atom)->(r:Result<(),()>)
    requires super::allocation_ready(&old(s).terms),super::lambda_data(&old(s).terms,l),super::atom_of(super::tree_at(&old(s).terms,goal))==Some(expected)
    ensures final(s).terms.keeps(&old(s).terms),r.is_ok() ==> super::lambda_rule(l.shape,expected)
{
    let o=Ghost(Origin{arena:s.terms,input:l});
    let t=Handle{identity:l.root,row:Row::Complex(Extra::Apply(l))};
    let e=Handle{identity:goal,row:literal(expected)};
    proof {saved(s,o@);literal_backed(s,o@,goal,expected);}
    let mut cache=Cache::new();drive(s,o,t,e,&mut cache)?;Ok(())
}
}
}"""
    )
    module = (
        module.replace(",sig:&[super::Declaration]", "")
        .replace(",sig@==o@.signature", "")
        .replace("sig@==origin@.signature,", "")
        .replace("&mut context,sig)", "&mut context)")
    )
    entry = "    if ctx.len()==0 && function_signature(sig) && call_shape(t).is_some() && atom_of(ty).is_some() {"
    code = change(
        code,
        entry,
        """    if ctx.len()==0 && lambda_application(t).is_some() && atom_of(ty).is_some() {
        lambda_rule(lambda_application(t).unwrap(),atom_of(ty).unwrap())
    } else """
        + entry.strip(),
    )
    entry = "    if bindings.is_empty() && select_functions(arena,&c.signature) {"
    code = change(
        code,
        entry,
        """    if bindings.is_empty() {
        if let (Some(l),Some(t))=(observe_lambda_application(arena,term),observe(arena,expected)) {
            lambda_driver::check(arena,l,expected,t)?;return Ok(());
        }
    }
    assert(bindings.len()>0 || lambda_application(tree_at(&arena.terms,term)).is_none() || atom_of(tree_at(&arena.terms,expected)).is_none());
"""
        + entry,
    )
    return code + "\nverus! {\n" + text("lambda_rules.rs.in") + "\n}\n" + module


def check_controls(verus, compiler, code, out):
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    originals = frames(typing)
    for name, tag, before, after, diagnostic in (
        (
            "bind_lambda_body",
            "DOMAIN",
            "context.bindings.push(domain);",
            "context.bindings.push(body);",
            "assert(bindings@ =~= seq![l.domain])",
        ),
        (
            "codomain_from_annotation",
            "BODY",
            "codomain: inferred,",
            "codomain: domain,",
            "insert_pi(s,o,domain,domain,t)",
        ),
        (
            "retain_lambda_binding",
            "BODY",
            "context.bindings.truncate(prefix);",
            "context.bindings.truncate(prefix.saturating_add(1));",
            "final(bindings)@==old(bindings)@",
        ),
    ):
        head = {
            "BODY": r"Pending::LambdaBody \{ domain, prefix \}",
            "DOMAIN": r"Pending::LambdaDomain \{ domain, body \}",
        }[tag]
        original_arm = arm(typing, head)
        source = change(typing, original_arm, change(original_arm, before, after))
        changed = frames(source)[tag]
        verify_case(
            verus,
            out,
            name,
            change_in_module(code, "lambda_driver", originals[tag], changed),
            diagnostic,
            function="infer_function",
            module="lambda_driver",
        )
    before = "if let (Some(l),Some(t))=(observe_lambda_application(arena,term),observe(arena,expected)) {"
    after = "if let (Some(l),Some(t))=(None::<LambdaInput>,observe(arena,expected)) {"
    verify_case(
        verus,
        out,
        "skip_lambda",
        change(code, before, after),
        "lambda_application(tree_at(&arena.terms,term)).is_none()",
        function="selected_context",
    )
    observed = run_example(compiler, out, "lambda_application")
    if (
        "Lambda-headed applications: 23 public receiver decisions matched."
        not in observed.splitlines()
    ):
        raise ValueError(observed)
    (out / "compiled.log").write_text(observed, encoding="utf8")
