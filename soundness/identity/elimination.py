"""Translate the data carried between the identity-elimination continuations."""

from pathlib import Path

from soundness.application.check import arm, change, one

HERE = Path(__file__).resolve().parent


# Multiline variant patterns accept Rust's trailing comma.
def variant(name, members):
    fs = r",\s*".join(members.split())
    return name + r" \{\s*" + fs + r",?\s*\}"


def part(src, name, members, wrapper=False):
    pattern = variant(name, members)
    if wrapper:
        pattern = r"Some\(" + pattern + r"\)"
    return " ".join(arm(src, pattern).split())


def translate(src):
    entry = part(src, "Term::IdElim", "motive base endpoint proof")
    proof = part(src, "Pending::IdentityProof", "motive base endpoint proof")
    endpoint = part(src, "Pending::IdentityEndpoint", "elimination recorded", True)
    use = part(src, "Compared::Endpoint", "elimination recorded")
    motive = part(src, "Pending::MotiveType", "motive scrutinee_type use_kind")
    domain = part(
        src, "Pending::MotiveDomain", "motive domain codomain scrutinee_type use_kind"
    )
    cmp = part(
        src, "Compared::Motive", "motive domain codomain scrutinee_type use_kind"
    )
    build = " ".join(arm(src, r"MotiveUse::Identity\(elimination\)").split())
    inner = part(
        src,
        "Pending::IdentityMotiveDomain",
        "elimination proof_domain motive_codomain expected_domain prefix",
    )
    formed = part(
        src,
        "Compared::IdentityMotive",
        "elimination proof_domain motive_codomain expected_domain prefix",
    )
    result = part(src, "Pending::IdentityBase", "motive endpoint proof", True)
    for body, expected in [
        (
            entry,
            "pending.push(Pending::IdentityProof { motive, base, endpoint, proof, });",
        ),
        (
            proof,
            "let Term::Id { ty, left: fixed, right: recorded, } = arena.get(head) else",
        ),
        (
            proof,
            "let elimination = IdentityElimination { motive, base, endpoint, proof, ty, fixed, };",
        ),
        (proof, "pending.push(Pending::IdentityEndpoint { elimination, recorded, });"),
        (endpoint, "value.require_checked();"),
        (
            endpoint,
            "pending.push(Pending::Compared(Compared::Endpoint { elimination, recorded, }));",
        ),
        (use, "let motive = elimination.motive;"),
        (
            use,
            "scrutinee_type: elimination.ty, use_kind: MotiveUse::Identity(elimination)",
        ),
        (motive, "let Term::Pi { domain, codomain } = arena.get(head) else"),
        (motive, "current = Operation::Infer(domain);"),
        (domain, "inferred_sort(arena, &context, domain, inferred, budget)?"),
        (cmp, "weak_head_normalize( arena, context.signature(), codomain, budget, )?"),
        (
            build,
            "let Term::Pi { domain: proof_domain, codomain: motive_codomain, } = arena.get(head) else",
        ),
        (build, "let bound = arena.insert(Term::Variable(0));"),
        (build, "ty: shifted_ty, left: shifted_fixed, right: bound,"),
        (build, "current = Operation::Infer(proof_domain);"),
        (inner, "inferred_sort(arena, &context, proof_domain, inferred, budget)?"),
        (inner, "proof_domain, motive_codomain, expected_domain, prefix,"),
        (formed, "context.bindings.truncate(prefix);"),
        (
            formed,
            "weak_head_normalize( arena, context.signature(), motive_codomain, budget, )?",
        ),
        (
            formed,
            "Term::Sort(Sort::Type(_)) => {} Term::Sort(Sort::Strict(_)) => { return Err(",
        ),
        (formed, "function: at_fixed, argument: refl,"),
        (
            formed,
            "motive: elimination.motive, endpoint: elimination.endpoint, proof: elimination.proof,",
        ),
        (result, "value.require_checked();"),
        (result, "function: at_endpoint,"),
    ]:
        if body.count(expected) != 1:
            raise ValueError("Review the identity eliminator: " + expected)
    for body in (use, cmp, formed):
        if body.count("if !equal { return Err(") != 1:
            raise ValueError("Review the identity conversion refusal")
    for body in (proof, motive):
        if (
            body.count(
                "weak_head_normalize( arena, context.signature(), inferred, budget, )?"
            )
            != 1
        ):
            raise ValueError("Review head inference")
    q = r"Query::ordinary\( ([\w.]+), ([\w.]+), ([\w.]+), \)"
    ck = r"Operation::Check \{ term: ([\w.]+), expected: ([\w.]+), \}"
    g = {}

    def select(names, body, pat):
        match = one(body, pat)
        g.update(
            zip(
                names.split(),
                match if isinstance(match, tuple) else (match,),
                strict=True,
            )
        )

    select("PROOF", entry, r"current = Operation::Infer\((\w+)\)")
    select("ENDPOINT ENDTY", proof, ck)
    select("RECORDED SUPPLIED SHAREDTY", endpoint, q)
    select("MOTIVE", use, r"current = Operation::Infer\((\w+)\)")
    select("DOM CARRIER S", domain, q)
    select("BIND", build, r"context.bindings.push\((\w+)\)")
    select("LIFTA", build, r"let shifted_ty = shift\(arena, ([\w.]+), 0, 1\)")
    select("LIFTX", build, r"let shifted_fixed = shift\(arena, ([\w.]+), 0, 1\)")
    select("PD EXPECTED U", inner, q)
    select("REFLA REFLX", formed, r"Term::Refl \{ ty: ([\w.]+), value: ([\w.]+), \}")
    select(
        "BASEM BASEX",
        formed,
        r"let at_fixed = arena.insert\(Term::Apply \{ function: ([\w.]+), argument: ([\w.]+), \}\)",
    )
    select("BASE BASETY", formed, ck)
    select(
        "RETM RETY",
        result,
        r"let at_endpoint = arena.insert\(Term::Apply \{ function: (\w+), argument: (\w+), \}\)",
    )
    select("RETP", result, r"function: at_endpoint, argument: (\w+),")
    for name, required in (
        ("S", "shared_domain"),
        ("U", "shared_domain"),
        ("EXPECTED", "expected_domain"),
        ("BASETY", "base_type"),
    ):
        if g.pop(name) != required:
            raise ValueError("Review identity type selection")
    names = {
        "proof": "p",
        "endpoint": "y",
        "ty": "A",
        "recorded": "z",
        "motive": "m",
        "domain": "dom",
        "scrutinee_type": "A",
        "fixed": "x",
        "proof_domain": "pd",
        "base": "base",
    }
    template = (HERE / "Elimination.lean.in").read_text(encoding="utf-8")
    for k, v in g.items():
        template = change(
            template, "@@" + k + "@@", names[v.removeprefix("elimination.")]
        )
    return template
