"""Use CheckLambdaDomain and Compared::Annotation at the concrete request entry."""

import re

from soundness.application.check import arm, change, one
from soundness.ground.application_driver import text
from soundness.ground.application_frames import audit_pi_head
from soundness.ground.declarations import KERNEL
from soundness.ground.driver import matching, restrict_match
from soundness.ground.product_frames import exact, function_block
from soundness.receiver.example import run_example
from soundness.structural import shifted
from soundness.verus_run import verify_case


def audit_literal_variable(typing, term):
    # The mixed pair reaches the final arm of both Rust matches. Fail on a
    # new pattern we cannot classify, including a guard on a reachable pair.
    scalar = {"Sort", "Two", "TwoZero", "TwoOne", "Empty"}
    side = r"(?:Term::(\w+)(?:\s*\{[^{}]*\}|\([^()]*\))?|\w+)"
    pair = re.compile(r"\(\s*" + side + r"\s*,\s*" + side + r"\s*,?\s*\)")

    def mixed_default(pattern):
        if pattern == "_":
            return True
        for alternative in pattern.partition(" if ")[0].split("|"):
            m = pair.fullmatch(alternative.strip())
            if m is None or (m[1] in scalar | {None} and m[2] in {"Variable", None}):
                raise ValueError("Review literal/variable comparison arm: " + pattern)
        return False

    restrict_match(typing, "Ok(match (arena.get(left), arena.get(right)) {", mixed_default)
    payload = function_block(term, "fn payloads_equal(&self, other: &Term) -> bool {")
    # Macro-generated compound cases match the same constructor on both sides.
    payload = change(payload, "$((Term::$variant { .. }, Term::$variant { .. }) => true,)+", "")
    restrict_match(payload, "match (self, other) {", mixed_default)


def attach(code, compiler, mutation=None):
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    if mutation:
        typing = change(typing, *mutation)
    audit_literal_variable(typing, (compiler / KERNEL / "term.rs").read_text(encoding="utf8"))
    audit_pi_head((compiler / KERNEL / "conversion.rs").read_text(encoding="utf8"), ("Pi", "Variable"))
    start = code.index("mod product_driver {")
    end = matching(code, code.index("{", start))
    m = code[start:end].replace("mod product_driver", "mod checked_abstraction")
    m = m[: m.index("spec fn query_for(")]
    m = change(
        m,
        "product:super::ProductInput, checked_bounds:bool }",
        "product:super::ProductInput, checked_bounds:bool,bare:super::BareLambda }",
    )
    # Formation reads the codomain under the target domain first. A body
    # variable can use that same literal type only after both annotations
    # compare equal, even when their arena handles differ.
    m = change(
        m,
        "h==o.product.codomain && o.product.shape.fiber is Variable",
        "(h==o.product.codomain && o.product.shape.fiber is Variable) || (h==o.bare.body && o.bare.syntax.body is Variable)",
    )
    m = change(
        m,
        "o.product.shape.fiber->Variable_0,o.product.shape.domain",
        "if h==o.product.codomain && o.product.shape.fiber is Variable {o.product.shape.fiber->Variable_0} else {o.bare.syntax.body->Variable_0},o.product.shape.domain",
    )
    m = change(
        m,
        "super::supplied(&o.arena,o.term,o.product) &&",
        "super::supplied(&o.arena,o.term,o.product) && super::direct_target(o.product.shape) && super::bare_data(&o.arena,o.bare) &&",
    )
    m = change(
        m,
        "proof fn literal_backed(",
        """proof fn for_bare(s:&Storage,o:Origin)
    requires stable(s,o) ensures super::bare_data(&s.terms,o.bare),super::supplied(&s.terms,o.term,o.product)
{
    super::old_witness(&o.arena,&s.terms,super::physical(o.bare.root));
    super::old_witness(&o.arena,&s.terms,super::physical(o.bare.body));
    super::old_witness(&o.arena,&s.terms,super::physical(o.bare.domain));
    super::old_witness(&o.arena,&s.terms,super::physical(o.term));
    super::old_witness(&o.arena,&s.terms,super::physical(o.product.domain));
    super::old_witness(&o.arena,&s.terms,super::physical(o.product.codomain));
}
proof fn literal_backed(""",
    )
    h = m.index("proof fn literal_backed(")
    b = m.index("\n{", h) + 2
    m = m[:b] + "for_bare(s,o);" + m[b:]
    i = m.index("        bindings.len()==0 || bindings@==seq![o@.product.domain],")
    j = m.index("    ensures ", i)
    m = m[:i] + "        in_scope(o@,bindings@,h)\n" + m[j:]
    m = change(
        m,
        "proof {super::old_witness(&o@.arena,&s.terms,super::physical(stored));",
        "proof {for_bare(s,o@);super::old_witness(&o@.arena,&s.terms,super::physical(stored));",
    )
    m = change(
        m,
        "fn normal(term:Handle)->(r:Result<Handle,()>) requires !(term.row is Complex),",
        "fn normal(term:Handle)->(r:Result<Handle,()>)",
    )
    # Both comparison operands are leaves. Inference on the left always
    # produces a literal. The right operand may also be the bound variable.
    m = change(m, "!(left.row is Complex),!(right.row is Complex),",
               "!(left.row is Complex),!(right.row matches Row::Complex(Extra::Product(_))),")
    m = change(m, "&& !(q.terms.right.row is Complex)",
               "&& !(q.terms.right.row matches Row::Complex(Extra::Product(_)))")
    m = change(
        m,
        "enum Pending {",
        """enum Pending {
    ExpectedAbstraction{source:super::H,expected:Handle},
    CheckLambdaDomain{domain:Handle,body:Handle,expected_domain:Handle,codomain:Handle},
    CheckLambdaAnnotation{domain:Handle,body:Handle,expected_domain:Handle,codomain:Handle,shared_domain:Handle},
    ComparedAnnotation{domain:Handle,body:Handle,expected_domain:Handle,codomain:Handle},""",
    )
    direct = text("direct_check.rs.in")
    body_operand = one(typing, r"comparison::Query::ordinary\(inferred, (expected|inferred), shared_type\)")
    direct = change(direct, "Query::ordinary(inferred,expected,shared_type)",
                    f"Query::ordinary(inferred,{body_operand},shared_type)")
    argument = re.search(
        r"let query\s*=\s*comparison::Query::ordinary\(domain, (domain|expected_domain), shared_domain\);",
        typing,
    )
    annotated = arm(
        typing,
        r"Compared::Annotation \{\s*domain,\s*body,\s*expected_domain,\s*codomain,\s*\}",
    )
    action = re.search(
        r"context\.bindings\.push\((body|domain)\);\s*current = Operation::Check \{\s*term: body,\s*expected: (codomain|domain),",
        annotated,
    )
    if argument is None or action is None:
        raise ValueError("Review the lambda annotation query and body check")
    direct = change(
        direct,
        "let query=Query::ordinary(domain,expected_domain,shared_domain);",
        "let query=Query::ordinary(domain," + argument[1] + ",shared_domain);",
    )
    direct = change(
        direct,
        "bs.push(domain.identity);\n    check_scalar(s,o,body,codomain,",
        "bs.push("
        + action[1]
        + ".identity);\n    check_scalar(s,o,body,"
        + action[2]
        + ",",
    )
    projection = [
        f"let query=comparison::Query::ordinary(inferred,{body_operand},shared_type);"
        "pending.push(Pending::Compared(Compared::Check{expected,actual:inferred,}));current=Operation::Convert(query);break;",
        "Compared::Check{expected,actual}=>{if !equal{return Err(CoreError::TypeMismatch{expected,actual});}"
        "value=JudgmentValue::Checked;continue;}",
        "pending.push(Pending::CheckLambdaDomain{domain,body,expected_domain,codomain,});current=Operation::Infer(expected_domain);continue;",
        "let domain_sort=inferred_sort(arena,&context,expected_domain,inferred,budget,)?;let shared_domain=arena.insert(Term::Sort(domain_sort));pending.push(Pending::CheckLambdaAnnotation{domain,body,expected_domain,codomain,shared_domain,});",
        "if arena.structurally_equal(domain,expected_domain){value=JudgmentValue::Checked;continue;}current=Operation::Check{term:domain,expected:shared_domain,};break;",
        "let query=comparison::Query::ordinary(domain,"
        + argument[1]
        + ",shared_domain);pending.push(Pending::Compared(Compared::Annotation{domain,body,expected_domain,codomain,}));current=Operation::Convert(query);break;",
        "context.bindings.push("
        + action[1]
        + ");current=Operation::Check{term:body,expected:"
        + action[2]
        + ",};break;",
    ]
    for actual in projection:
        exact(typing, actual)
    head = "    if ctx.len()==0 && lambda_application(t).is_some() && atom_of(ty).is_some() {"
    code = change(
        code,
        head,
        """    if ctx.len()==0 && abstraction_shape(t).is_some() && (product_shape(ty) matches Some(p) && direct_target(p)) {
        direct_rule(abstraction_shape(t).unwrap(),product_shape(ty).unwrap())
    } else """
        + head.strip(),
    )
    head = "    if bindings.is_empty() {\n        if let (Some(l),Some(t))=(observe_lambda_application"
    code = change(
        code,
        head,
        """    if bindings.is_empty() {
        if let (Some(l),Some(p))=(observe_bare(arena,term),observe_product(arena,expected)) {
            if observes_direct_target(p.shape) {
                checked_abstraction::check(arena,l,expected,p)?;return Ok(());
            }
        }
    }
    assert(bindings.len()>0 || abstraction_shape(tree_at(&arena.terms,term)).is_none() || product_shape(tree_at(&arena.terms,expected)).is_none()
        || !direct_target(product_shape(tree_at(&arena.terms,expected)).unwrap()));
"""
        + head,
    )
    return (
        code
        + "\nverus! {\n"
        + text("direct_abstraction.rs.in")
        + "\n}\n"
        + m
        + direct
        + "\n}\n}\n"
        + shifted.module(compiler)
    )


def source_controls(verus, compiler, base, out):
    typing = (compiler / KERNEL / "typing.rs").read_text(encoding="utf8")
    term = (compiler / KERNEL / "term.rs").read_text(encoding="utf8")
    for name, source, header, result in (
        ("head", typing, "Ok(match (arena.get(left), arena.get(right)) {", "Step::Complete(true)"),
        ("payload", term, "fn payloads_equal(&self, other: &Term) -> bool {\n            match (self, other) {", "true"),
    ):
        changed = change(source, header, header + "\n (Term::Two, Term::Variable(_)) => " + result + ",")
        try:
            audit_literal_variable(changed if name == "head" else typing, changed if name == "payload" else term)
        except ValueError as error:
            if "Review literal/variable comparison arm" not in str(error):
                raise
        else:
            raise AssertionError(f"The projection erased a reachable {name} comparison")
    checked = arm(
        typing,
        r"Compared::Annotation \{\s*domain,\s*body,\s*expected_domain,\s*codomain,\s*\}",
    )
    for name, before, after, diagnostic in (
        (
            "annotation_against_itself",
            "comparison::Query::ordinary(domain, expected_domain, shared_domain)",
            "comparison::Query::ordinary(domain, domain, shared_domain)",
            "super::direct_rule(bare.syntax,p.shape)",
        ),
        (
            "body_bound_to_itself",
            checked,
            change(
                checked,
                "context.bindings.push(domain);",
                "context.bindings.push(body);",
            ),
            "check_scalar(s,o,body,codomain",
        ),
        (
            "body_checked_at_domain",
            checked,
            change(checked, "expected: codomain,", "expected: domain,"),
            "super::direct_rule(bare.syntax,p.shape)",
        ),
    ):
        verify_case(
            verus,
            out,
            name,
            attach(base, compiler, (before, after)),
            diagnostic,
            module="checked_abstraction",
            function="check",
        )
    program = attach(base, compiler)
    verify_case(
        verus, out, "compare_body_type_to_itself",
        attach(base, compiler, (
            "comparison::Query::ordinary(inferred, expected, shared_type)",
            "comparison::Query::ordinary(inferred, inferred, shared_type)",
        )),
        "proves_row(term.row,expected.row)", module="checked_abstraction", function="check_scalar",
    )
    before = "if let (Some(l),Some(p))=(observe_bare(arena,term),observe_product(arena,expected)) {"
    after = "if let (Some(l),Some(p))=(None::<BareLambda>,observe_product(arena,expected)) {"
    verify_case(
        verus,
        out,
        "skip_direct_lambda",
        change(program, before, after),
        "abstraction_shape(tree_at(&arena.terms,term)).is_none()",
        function="selected_context",
    )


def controls(verus, compiler, base, out):
    source_controls(verus, compiler, base, out)
    observed = run_example(compiler, out, "nested_lambdas")
    if "Universal lambda goals: 17 public receiver refusals matched." not in observed.splitlines():
        raise ValueError(observed)
    if (
        "Direct and nested lambda applications: 38 public receiver decisions matched."
        not in observed.splitlines()
    ):
        raise ValueError(observed)
    if (
        "Open replacements: 8 public receiver decisions matched."
        not in observed.splitlines()
    ):
        raise ValueError(observed)
    (out / "compiled.log").write_text(observed, encoding="utf8")
