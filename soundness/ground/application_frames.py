"""Project the ordinary-argument arms from the production application driver."""

import re

from soundness.application.check import arm, change, one
from soundness.ground.driver import restrict_match
from soundness.ground.product_frames import exact


def audit_pi_head(conversion, inert=("Pi",)):
    # The generated normalizer retains the production loops and default arms.
    # These constructors must reach the default arm of each source match.
    def default(pattern):
        if pattern == "_":
            return True
        for alt in pattern.split("|"):
            case = re.fullmatch(r"Term::(\w+)\s*\{[^{}]*\}", alt.strip())
            if case is None or case[1] in inert:
                raise ValueError(
                    f"Review reachable {'/'.join(inert)} normalization pattern: {pattern}"
                )
        return False

    for header in ("match arena.get(current) {", "match node {"):
        restrict_match(conversion, header, default)


def infer(body):
    return change(change(body, "break;", ""), "Operation::Infer(", "(").strip()


def arms(typing, substitution):
    entry = arm(typing, r"Term::Apply \{ function, argument \}")
    entry = change(
        change(entry, "continue;", ""), "Operation::Infer(function)", "function"
    )
    function = arm(typing, r"Pending::ApplyFunction \{ function, argument \}")
    exact(
        function,
        """let head=weak_head_normalize(arena,context.signature(),inferred,budget,)?;
        let Term::Pi{domain,codomain}=arena.get(head) else {
        return Err(CoreError::NotAFunction{function,actual_type:head,});};""",
    )
    exact(function, "if matches!(arena.node(argument),Term::Pair{..})")
    ordinary = one(function, r"\} else \{(.*?break;)\s*\}\s*$")
    argument = arm(
        typing, r"Pending::ApplyArgument \{\s*domain,\s*codomain,\s*argument,\s*\}"
    )
    domain = arm(
        typing,
        r"Pending::ApplyDomain \{\s*domain,\s*codomain,\s*argument,\s*argument_type,\s*\}",
    )
    exact(
        domain,
        "let domain_sort=inferred_sort(arena,&context,domain,inferred,budget)?; let shared_type=arena.insert(Term::Sort(domain_sort));",
    )
    query = domain[domain.index("let query") :]
    query = change(query, "comparison::Query", "Query")
    query = change(
        query, "Pending::Compared(Compared::Argument", "Pending::ComparedArgument"
    )
    query = change(query, "}));", "});")
    query = change(
        change(query, "current = Operation::Convert(query);", "let q=query;"),
        "break;",
        "",
    )
    compared = arm(
        typing,
        r"Compared::Argument \{\s*domain,\s*codomain,\s*argument,\s*argument_type,\s*\}",
    )
    compared = change(
        compared,
        one(
            compared,
            r"(CoreError::ArgumentTypeMismatch \{\s*expected: domain,\s*actual: argument_type,\s*\})",
        ),
        "()",
    )
    compared = change(
        compared,
        one(
            compared,
            r"(value =\s*JudgmentValue::Inferred\(substitute\(arena, codomain, argument\)\);)",
        ),
        "let r=substitute_fiber(s,o,a,codomain,argument);",
    )
    exact(
        substitution,
        'remap(arena,body,0,Remapping::Substitute{argument}).expect("a term substitution has no universe parameters to refuse")',
    )
    exact(
        substitution,
        "(Self::Substitute{argument},Term::Variable(index))=>match index.cmp(&scope){ std::cmp::Ordering::Equal=>Ok(shift(arena,argument,0,scope)),",
    )
    exact(substitution, "if amount==0{return term;}")
    exact(
        substitution,
        "let changed=slots.iter().zip(children).any(|((child,_),new)|child!=new);",
    )
    exact(
        substitution,
        "let result=if changed{let rebuilt=node.with_children(&children[..slots.len()]);arena.insert(rebuilt)}else{term};",
    )
    exact(substitution, "if old_level.parameter_arity()==0{return Ok(term);}")
    exact(substitution, "_=>Ok(term),")
    exact(substitution, "if operation.preserves(arena,root,scope){return Ok(root);}")
    exact(
        substitution,
        "Self::Shift{..}|Self::Substitute{..}=>arena.required_bindings(term).is_some_and(|required|required<=scope),",
    )
    return {
        "ENTRY": entry,
        "ORDINARY": infer(ordinary),
        "ARGUMENT": infer(argument),
        "QUERY": query,
        "COMPARED": compared,
    }
