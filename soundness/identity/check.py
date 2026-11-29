import re
from pathlib import Path

import verify
from soundness.application.check import BLOB, TYPING, arm, change
from soundness.identity.elimination import translate

HERE = Path(__file__).resolve().parent


def fields(body, pattern):
    compressed = " ".join(body.split())
    m = re.fullmatch(pattern, compressed)
    if m is None:
        raise ValueError(f"Review identity continuation: {compressed}")
    return m.groups()


def program(raw):
    entry = arm(raw, r"Term::Id \{ ty, left, right \}")
    refl = arm(raw, r"Term::Refl \{ ty, value \}")
    for code, sub in (
        (entry, "Formation { left, right }"),
        (refl, "Reflexivity { value }"),
    ):
        fields(
            code,
            r"pending.push\(Pending::IdentityDomain \{ ty, use_kind: IdentityUse::"
            + re.escape(sub)
            + r", \}\); current = Operation::Infer\(ty\); continue;",
        )
    domain = arm(raw, r"Pending::IdentityDomain \{ ty, use_kind \}")
    fs = arm(domain, r"IdentityUse::Formation \{ left, right \}")
    rs = arm(domain, r"IdentityUse::Reflexivity \{ value \}")
    ds = " ".join(domain.split())
    head = ds.split("match use_kind", 1)[0]
    (strict,) = fields(
        head,
        r"let sort = inferred_sort\(arena, &context, ty, inferred, budget\)\?; if (!?)sort.is_strict\(\) \{ return Err\(CoreError::StrictIdentityDomain \{ domain: ty \}\); \}",
    )

    def check_args(code, continuation):
        return fields(
            code,
            re.escape(continuation)
            + r" current = Operation::Check \{ term: (\w+), expected: (\w+), \};(?: break;)?",
        )

    left, lt = check_args(
        fs, "pending.push(Pending::IdentityLeft { ty, right, sort });"
    )
    val, vt = check_args(rs, "pending.push(Pending::ReflexivityValue { ty, value });")
    next_arm = arm(raw, r"Some\(Pending::IdentityLeft \{ ty, right, sort \}\)")
    right, rt = check_args(
        next_arm,
        "value.require_checked(); pending.push(Pending::IdentityRight { sort });",
    )
    end = arm(raw, r"Some\(Pending::IdentityRight \{ sort \}\)")
    fields(
        end,
        r"value.require_checked\(\); value = JudgmentValue::Inferred\(arena.insert\(Term::Sort\(sort\)\)\);",
    )
    value = arm(
        raw, r"Some\(Pending::ReflexivityValue \{\s*ty,\s*value: endpoint,\s*\}\)"
    )
    a, b = fields(
        value,
        r"value.require_checked\(\); value = JudgmentValue::Inferred\(arena.insert\(Term::Id \{ ty, left: (\w+), right: (\w+), \}\)\);",
    )

    def var(n):
        return {
            "ty": "ty",
            "left": "left",
            "right": "right",
            "value": "value",
            "endpoint": "value",
        }[n]

    sort = "strict" if strict else "relevant"
    src = f"""def infer (w : Children H L) : Input H → Option (Output H L)
  | .identity ty left right => do
    let .{sort} level ← w.inferSort ty | none
    if w.check {var(left)} {var(lt)} && w.check {var(right)} {var(rt)}
      then some (.sortType (.{sort} level)) else none
  | .refl ty value => do
    let .{sort} _ ← w.inferSort ty | none
    if w.check {var(val)} {var(vt)}
      then some (.identity ty {var(a)} {var(b)}) else none"""
    return change(
        (HERE / "Identity.lean.in").read_text(encoding="utf-8"), "@@PROGRAM@@", src
    )


def check(lean, compiler, out):
    pin = (verify.ROOT / "omega-revision").read_text().strip()
    if (
        verify.run(["git", "rev-parse", "HEAD"], cwd=compiler).strip() != pin
        or verify.run(
            ["git", "hash-object", "--path", TYPING, TYPING], cwd=compiler
        ).strip()
        != BLOB
    ):
        raise ValueError("Unexpected typing checker revision")
    out.mkdir(parents=True, exist_ok=True)
    raw = (compiler / TYPING).read_text(encoding="utf-8")
    for name, edits in [
        ("identity", None),
        (
            "wrong_left",
            (
                "IdentityUse::Formation { left, right } => {",
                "term: left,",
                "term: right,",
            ),
        ),
        (
            "wrong_right_type",
            (
                "Some(Pending::IdentityLeft { ty, right, sort })",
                "expected: ty,",
                "expected: right,",
            ),
        ),
        (
            "wrong_refl_endpoint",
            ("Some(Pending::ReflexivityValue {", "right: endpoint,", "right: ty,"),
        ),
        (
            "allow_strict",
            (
                "Pending::IdentityDomain { ty, use_kind } =>",
                "if sort.is_strict()",
                "if !sort.is_strict()",
            ),
        ),
    ]:
        source = raw
        if edits:
            start = source.index(edits[0])
            pos = source.index(edits[1], start)
            source = source[:pos] + edits[2] + source[pos + len(edits[1]) :]
        tested = out / (name + ".lean")
        tested.write_text(program(source), encoding="utf-8")
        report = verify.run(
            [lean, "-DwarningAsError=true", tested], expected=(1,) if edits else (0,)
        )
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if edits and not re.search(
            r":\d+:\d+: error: (unsolved goals|Tactic|Type mismatch)", report
        ):
            raise ValueError(report)
        if (
            not edits
            and "'Omega.Identity.infer_sound' depends on axioms: [propext, Quot.sound]"
            not in report
        ):
            raise ValueError(report)

    mutants = [
        ("j_proof", None),
        (
            "compare_endpoint_to_itself",
            (
                "recorded,\n                            elimination.endpoint,\n                            elimination.ty,",
                "elimination.endpoint,\n                            elimination.endpoint,\n                            elimination.ty,",
            ),
        ),
        (
            "wrong_bound_domain",
            (
                "let shifted_ty = shift(arena, elimination.ty, 0, 1);",
                "let shifted_ty = shift(arena, elimination.fixed, 0, 1);",
            ),
        ),
        (
            "reflexivity_at_other_endpoint",
            ("value: elimination.fixed,", "value: elimination.endpoint,"),
        ),
        (
            "return_fixed_endpoint",
            (
                "let at_endpoint = arena.insert(Term::Apply {\n                            function: motive,\n                            argument: endpoint,",
                "let at_endpoint = arena.insert(Term::Apply {\n                            function: motive,\n                            argument: proof,",
            ),
        ),
    ]
    for name, mutation in mutants:
        material = translate(change(raw, *mutation) if mutation else raw)
        target = out / (name + ".lean")
        target.write_text(material, encoding="utf-8")
        report = verify.run(
            [lean, "-DwarningAsError=true", target], expected=(1,) if mutation else (0,)
        )
        (out / (name + ".log")).write_text(report, encoding="utf-8")
        if mutation and not ("type mismatch" in report.lower() or "has type" in report):
            raise ValueError(report)
        if (
            not mutation
            and "'Omega.IdentityElimination.infer_sound' depends on axioms: [propext]"
            not in report
        ):
            raise ValueError(report)

    for name in (
        "identity_forms_at_the_carrier_level_and_refl_introduces",
        "identity_elimination_computes_on_refl_and_respects_the_ceiling",
        "identity_elimination_rejects_malformed_motives_and_endpoints",
    ):
        result = verify.run(
            ["mbx", "test", "--locked", "-p", "mathematical-kernel", "--lib", name],
            cwd=compiler,
        )
        (out / (name + ".log")).write_text(result, encoding="utf-8")
        if (
            not re.search(rf"test [^\s]*::{name} \.\.\. ok", result)
            or "1 passed; 0 failed" not in result
        ):
            raise ValueError(result)
