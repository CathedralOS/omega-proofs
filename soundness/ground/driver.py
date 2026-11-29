"""Verify the closed-atom specialization of the pinned Rust continuation loop."""

import argparse
from pathlib import Path
import re

from soundness.application.check import change, one
from soundness.conversion.check import read
from soundness.ground.equality import literal_levels, structural
from soundness.verus_run import verify_case

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def matching(text, start):
    """Rust delimiters after erasing line comments. Ignore quoted diagnostic text."""
    expected = []
    for token in re.finditer(r'"(?:\\.|[^"\\])*"|[(){}\[\]]', text[start:]):
        char = token.group()
        if char.startswith('"'):
            continue
        if char in "([{":
            expected.append({"(": ")", "[": "]", "{": "}"}[char])
        elif not expected or expected.pop() != char:
            raise ValueError("Unbalanced Rust delimiters")
        if not expected:
            return start + token.end()
    raise ValueError("Unterminated Rust expression")


def excludes_atoms(pattern):
    atoms = {"Sort", "Two", "TwoZero", "TwoOne", "Empty"}
    alternatives = pattern.partition(" if ")[0].split("|")
    return all(set(re.findall(r"Term::(\w+)", arm)) - atoms for arm in alternatives)


def change_in_module(code, module, before, after):
    if module is None:
        return change(code, before, after)
    start = code.index("mod " + module + " {")
    stop = matching(code, code.index("{", start))
    return code[:start] + change(code[start:stop], before, after) + code[stop:]


def restrict_match(text, header, keep, fallback="", *, check_terms=False):
    """Preserve the bodies and ordering of the arms inhabited by the specialized enums."""
    start = text.index(header) + len(header)
    stop = matching(text, start - 1) - 1
    arms = []
    i = start
    while i < stop:
        if text[i].isspace() or text[i] == ",":
            i += 1
            continue
        arrow = text.index("=>", i, stop)
        pattern = " ".join(text[i:arrow].split())
        j = arrow + 2
        while text[j].isspace():
            j += 1
        if text[j] == "{":
            end = matching(text, j)
        else:
            end = j
            while end < stop and text[end] != ",":
                if text[end] in "([{":
                    end = matching(text, end)
                else:
                    end += 1
        if keep(pattern):
            arms.append(text[i:end] + ",")
        elif check_terms and not excludes_atoms(pattern):
            raise ValueError(
                f"Cannot exclude a reachable atomic pattern in {header}: {pattern}"
            )
        i = end
    return text[:start] + "\n" + "\n".join(arms) + fallback + "\n" + text[stop:]


def project_loop(raw):
    raw = re.sub(r"//[^\n]*", "", raw)
    body = one(
        raw,
        r"fn drive_in_context<'a>\(.*?-> Result<JudgmentValue, CoreError> \{(.*?)^    \}",
    )
    body = restrict_match(
        body,
        "match current {",
        lambda p: not p.startswith("Operation::CheckConversion("),
    )
    body = restrict_match(
        body, "match arena.get(term) {", lambda p: p == "node", check_terms=True
    )
    for variant in ("Pair", "Lambda"):
        start = body.index("if let Term::" + variant)
        opening = body.index("= arena.get(term) {", start) + len("= arena.get(term) ")
        body = body[:start] + body[matching(body, opening) :]
    allowed = (
        "RememberInference",
        "ConversionScope",
        "Conversion(",
        "CheckScope",
        "Compared",
    )
    body = restrict_match(
        body,
        "match pending.pop() {",
        lambda p: (
            p in ("Some(frame)", "None")
            or p.startswith(tuple("Some(Pending::" + k for k in allowed))
        ),
    )
    body = restrict_match(
        body, "match conclusion {", lambda p: p.startswith("Compared::Check {")
    )
    body = restrict_match(
        body,
        "match frame {",
        lambda p: p.startswith(("Pending::CheckExpected {", "Pending::CheckActual {")),
        "_ => unreachable!(),",
    )
    # The two marked dispatches consume atoms or their irreducible comparison heads.
    body = restrict_match(
        body,
        "match work.resume(arena, &mut context, value, budget)? {",
        lambda p: p == "comparison::Step::Complete(equal)",
    )
    body = change(
        body,
        "match work.resume(arena, &mut context, value, budget)? {",
        "match resume(work,value,Ghost(world(storage)))? {",
    )
    body = change(
        body,
        "let mut context = context.clone();",
        "let mut context = Vec::<u8>::new();",
    )
    body = body.replace("context.bindings", "context")
    # All reached contexts are empty. Both the closed shortcut and interning
    # the empty binder suffix select scope zero.
    body = change(
        body,
        one(
            body,
            r"(let scope = if arena.required_bindings\(term\) == Some\(0\) \{\s*InferenceScope\(0\)\s*\} else \{\s*inferred_types.scope\(&context\)\s*\};)",
        ),
        "let scope=0usize;",
    )
    body = change(
        body,
        "if let Some(&ty) = inferred_types.types.get(&(scope, term))",
        "if let Some(ty) = cache.get((scope, term))",
    )
    body = change(body, "inferred_types.types.insert", "cache.insert")
    body = change(
        body,
        "arena.insert(Term::Sort(expected_sort))",
        """{
        let ghost before=world(storage);
        let result=store(storage,origin,expected_sort);
        proof {retain(before,world(storage),pending@,cache);}
        result?
    }""",
    )
    body = change(body, "match arena.get(term) {", "match term {")
    body = change(
        body,
        "infer_leaf_type(arena, &context, node)?",
        """{
        let ghost before=world(storage);
        let result=infer_leaf(storage,origin,node);
        proof {retain(before,world(storage),pending@,cache);}
        result?
    }""",
    )
    body = change(
        body,
        "inferred_sort(arena, &context, expected, inferred, budget)?",
        "formed_sort(inferred)?",
    )
    body = change(body, "CoreError::TypeMismatch { expected, actual }", "()")
    body = body.replace("comparison::", "")
    # Both reachable inference-consuming continuations reschedule the driver.
    body = change(
        body, "                        value = JudgmentValue::Inferred(inferred);", ""
    )
    # The pre-pop assertions instantiate the existential for an inferred result.
    body = change(
        body,
        "match pending.pop() {",
        """
        let ghost saved = pending@;
        proof { if delivers(saved,value,term_input,expected_input) && value is Inferred {
            delivered_subject(saved,value,term_input,expected_input);
            let h=choose|h:Handle| inference(saved,h,term_input,expected_input) && proves_atom(h.row,(value->Inferred_0).row);
        }}
        match pending.pop() {""",
    )
    outer = """loop
        invariant stable(storage,origin@),cache.valid(world(storage)),stack_backed(world(storage),pending@),
            op_backed(world(storage),current),context.len()==0,running(pending@,current,term_input,expected_input),
    {"""
    inner = """loop
        invariant stable(storage,origin@),cache.valid(world(storage)),stack_backed(world(storage),pending@),
            value is Inferred ==> backed(world(storage),value->Inferred_0),
            context.len()==0,returning(pending@,value,term_input,expected_input),
    {"""
    matches = list(re.finditer(r"\bloop \{", body))
    if len(matches) != 2:
        raise ValueError("Review the production driver loops")
    a, b = matches
    return (
        body[: a.start()] + outer + body[a.end() : b.start()] + inner + body[b.end() :]
    )


def atomic_rules():
    rules = (HERE / "rules.rs.in").read_text(encoding="utf-8")
    return (
        rules[: rules.index("spec fn number")]
        + rules[
            rules.index("spec fn proves_atom") : rules.index(
                "spec fn ground_derivation"
            )
        ]
    )


def leaf(raw, term):
    body = one(
        raw, r"fn infer_leaf_type\(.*?-> Result<TermHandle, CoreError> \{(.*?)^\}"
    )
    body = restrict_match(
        body,
        "match node {",
        lambda p: (
            p
            in {
                "Term::Sort(sort)",
                "Term::Two",
                "Term::TwoZero | Term::TwoOne",
                "Term::Empty",
            }
        ),
        check_terms=True,
    )
    body = change(body, "Term::Sort(sort) =>", "Atom::Universe(_,n) =>")
    body = change(body, "check_level(context.level_arity(), &sort.level())?;", "")
    successor = one(
        term,
        r"Level::Constant\(value\) => (value\.checked_add\(\d+\))\.map\(Level::Constant\)",
    )
    body = change(
        body,
        "sort.level().successor().ok_or(CoreError::LevelOverflow)?",
        successor.replace("value", "n") + ".ok_or(())?",
    )
    body = re.sub(
        r"arena\.insert\(Term::Sort\(Sort::(Strict|Type)\((Level::Constant\(0\)|level)\)\)\)",
        lambda m: (
            "Atom::Universe("
            + ("true" if m[1] == "Strict" else "false")
            + ","
            + ("0" if m[2] == "Level::Constant(0)" else "level")
            + ")"
        ),
        body,
    )
    body = change(body, "arena.insert(Term::Two)", "Atom::Two")
    return body.replace("Term::", "Atom::")


def normalization(conversion):
    focus = one(
        conversion,
        r"^fn weak_head_focus\(.*?-> Option<\(TermHandle, usize\)> \{(.*?)^\}",
    )
    focus = restrict_match(focus, "match node {", lambda p: p == "_", check_terms=True)
    body = one(
        conversion,
        r"^pub fn weak_head_normalize_retaining\(.*?-> Result<TermHandle, CoreError> \{(.*?)^\}",
    )
    body = restrict_match(
        body, "match arena.get(current) {", lambda p: p == "_", check_terms=True
    )
    body = change(body, "match arena.get(current) {", "match current.row {")
    body = change(body, "weak_head_focus(arena.node(current))", "focus(current.row)")
    # Frames start empty, and the source focus match cannot push a frame for
    # an atom. Verus must prove the erased frame-consumption body unreachable.
    header = "while let Some((parent, slot)) = frames.pop() {"
    i = body.index(header)
    end = matching(body, i + len(header) - 1)
    body = body[:i] + "if frames.pop().is_some() {unreachable!();}" + body[end:]
    body = change(
        body, "'normalize: loop {", "loop invariant current==term,frames.len()==0, {"
    )
    body = change(
        body,
        "        loop {",
        "        loop invariant current==term,frames.len()==0, {",
    )
    return focus, body


def comparison(raw):
    resume = one(
        raw,
        r"pub\(super\) fn resume\(.*?-> Result<Step<'a>, CoreError> \{(.*?)^            \}",
    )
    resume = restrict_match(
        resume, "match self {", lambda p: p == "Self::SharedSort(query)"
    )
    resume = change(resume, "match self {", "match work {").replace(
        "Self::SharedSort", "Work::SharedSort"
    )
    resume = change(
        resume,
        "inferred_sort(arena, context, query.shared_type, inferred, budget)?",
        "formed_sort(inferred)?",
    )
    resume = change(resume, "sort.is_strict()", "matches!(sort,Atom::Universe(true,_))")
    resume = change(
        resume,
        "arena.structurally_equal_dag(query.terms.left, query.terms.right)",
        "structural(query.terms.left,query.terms.right,rows)",
    )
    resume = change(
        resume,
        "arena.structurally_equal_dag(left, right)",
        "structural(left,right,rows)",
    )
    for which in ("left", "right"):
        resume = change(
            resume,
            f"head(arena, context, query.terms.{which}, budget, query.retained)?",
            f"normal(query.terms.{which})?",
        )
    resume = change(
        resume,
        "enter_heads(\n                                    arena,\n                                    context,",
        "enter_heads(",
    )
    resume = change(resume, "                                    budget,\n", "")
    heads = one(
        raw, r"fn enter_heads<'a>\(.*?-> Result<Step<'a>, CoreError> \{(.*?)^        \}"
    )
    heads = restrict_match(
        heads,
        "match (arena.get(left), arena.get(right)) {",
        lambda p: (
            p.startswith(
                ("(Term::Sort(left), Term::Sort(right))", "(Term::Two, Term::Two)")
            )
            or p == "_"
        ),
        check_terms=True,
    )
    heads = change(heads, "            retained,", "")
    heads = change(
        heads, "(arena.get(left), arena.get(right))", "(left.row, right.row)"
    )
    heads = change(
        heads,
        "(Term::Sort(left), Term::Sort(right))",
        "(Atom::Universe(k,l),Atom::Universe(j,r))",
    )
    heads = change(heads, "sorts_equal(&left, &right)", "sorts_equal((k,l),(j,r))")
    return heads.replace("Term::", "Atom::"), resume


def generate(sources, storage=None):
    raw = sources["typing.rs"]
    rules = atomic_rules()
    infer = leaf(raw, sources["term.rs"])
    focus, normal = normalization(sources["conversion.rs"])
    sort = one(raw, r"^fn inferred_sort\(.*?-> Result<Sort, CoreError> \{(.*?)^\}")
    sort = change(
        sort,
        "weak_head_normalize(arena, context.signature(), inferred, budget)?",
        "normal(inferred)?",
    )
    sort = change(sort, "match arena.get(head)", "match head.row")
    sort = change(
        sort, "Term::Sort(sort) => Ok(sort)", "Atom::Universe(_,_) => Ok(head.row)"
    )
    sort = change(
        sort,
        "CoreError::NotASort {\n            term,\n            actual_type: head,\n        }",
        "()",
    )
    heads, compare = comparison(raw)
    ordinary = one(raw, r"pub\(super\) fn ordinary\(.*?-> Self \{(.*?)^            \}")
    ordinary = change(ordinary, "retained: &expand_all,", "")
    out = (HERE / "driver.rs.in").read_text(encoding="utf-8")
    if storage is None:
        storage = """struct Storage {rows:Ghost<Rows>} type Origin=bool;
spec fn stable(_s:&Storage,_origin:Origin)->bool {true}
spec fn world(s:&Storage)->Rows {s.rows@}
#[verifier::external_body]
fn store(_s:&mut Storage,_origin:Ghost<Origin>,row:Atom)->(r:Result<Handle,()>)
    ensures preserves(world(old(_s)),world(final(_s))),r matches Ok(h) ==> h.row==row && backed(world(final(_s)),h)
{unimplemented!()}"""
    for tag, value in (
        ("RULES", rules),
        ("STORAGE", storage),
        ("KEYS", (HERE.parent / "arena/physical_keys.rs.in").read_text(encoding="utf8")),
        ("INFER", infer),
        ("FOCUS", focus),
        ("NORMAL", normal),
        (
            "EQUALITY",
            structural(sources["term.rs"]) + "\n" + literal_levels(sources["term.rs"]),
        ),
        ("SORT", sort),
        ("ORDINARY", ordinary),
        ("HEADS", heads),
        ("COMPARE", compare),
        ("DRIVER", project_loop(raw)),
    ):
        out = change(out, "@@" + tag + "@@", value)
    return out


def function_receiver(compiler, source):
    from soundness.ground import application_driver, direct_lambda, lambda_driver, physical_substitution, products

    products_checked = products.attach(source, compiler)
    applications = application_driver.attach(products_checked, compiler)
    lambdas = lambda_driver.attach(applications, compiler)
    substituted = physical_substitution.attach(lambdas, compiler)
    return substituted, direct_lambda.attach(substituted, compiler)


def check(verus, compiler, out, receiver=None):
    from soundness.ground.concrete import specialize
    from soundness.ground import application_driver, direct_lambda, lambda_driver, named, physical_substitution, products
    from soundness.key_binding import tiny_parse, tiny_writer
    from soundness.structural import shifted
    from soundness.ground.declarations import check_controls as declaration_controls
    from soundness.ground import physical_functions

    kernel = read(compiler)
    for fragment in (
        "#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)] struct InferenceScope(usize);",
        "types: HashMap<(InferenceScope, TermHandle), TermHandle>,",
    ):
        if fragment not in " ".join(kernel["typing.rs"].split()):
            raise ValueError("Review the key of the inference cache")
    raw = kernel["typing.rs"]
    verify_case(verus, out, "atomic_driver", generate(kernel))
    from soundness.batch.check import reviewed

    sources = reviewed(compiler)
    if receiver is None:
        from soundness.importing.canonical_store import store_program
        from soundness.importing.concrete_pass import concrete_program

        stored = store_program(compiler, sources["certificate.rs"])
        receiver = concrete_program(compiler, sources, stored)
    composed = specialize(receiver, kernel, compiler)
    with_names = named.attach(composed, compiler)
    physical_functions.check(verus, compiler, out / "physical", with_names)
    with_keys = tiny_parse.attach(tiny_writer.attach(with_names, compiler))
    with_substitution, with_keys = function_receiver(compiler, with_keys)
    verify_case(verus, out, "atomic_receiver", with_keys)
    physical_substitution.controls(verus,compiler,with_substitution,out/"substitution")
    direct_lambda.controls(verus,compiler,with_substitution,out/"direct-lambdas")
    shifted.controls(verus,compiler,with_keys,out/"shifted-equality")
    shifted.compiled(compiler,out/"shifted-equality")
    lambda_driver.check_controls(verus, compiler, with_keys, out / "lambdas")
    application_driver.check_controls(verus, compiler, with_keys, out / "applications")
    products.check_controls(verus, compiler, with_keys, out / "products")
    tiny_parse.check_controls(verus, with_keys, out / "wire")
    tiny_writer.check_controls(verus, compiler, with_keys, out / "keys")
    named.check_controls(verus, compiler, with_keys, out / "names")
    declaration_controls(verus, compiler, composed, out / "declarations")
    for name, old, new, diagnostic in (
        (
            "early_success",
            "let mut current = operation;\n        loop {",
            "let mut current = operation;\n        loop {\n            if matches!(current, Operation::Check{..}) {return Ok(JudgmentValue::Checked);}",
            "postcondition not satisfied",
        ),
        (
            "cache_input_as_type",
            "inferred_types.types.insert((scope, term), ty);",
            "inferred_types.types.insert((scope, term), term);",
            "invariant not satisfied",
        ),
        (
            "compare_inferred_with_itself",
            "comparison::Query::ordinary(inferred, expected, shared_type)",
            "comparison::Query::ordinary(inferred, inferred, shared_type)",
            "invariant not satisfied",
        ),
    ):
        verify_case(
            verus,
            out,
            name,
            generate(dict(kernel, **{"typing.rs": change(raw, old, new)})),
            diagnostic,
        )
    for name, old, new in (
        (
            "accept_unequal_payloads",
            "if !left_node.payloads_equal(right_node) {\n                return false;",
            "if !left_node.payloads_equal(right_node) {\n                return true;",
        ),
        (
            "erase_literal_level",
            "form.constant.max(u64::from(*value) + offset)",
            "form.constant.min(u64::from(*value) + offset)",
        ),
    ):
        altered = change(kernel["term.rs"], old, new)
        verify_case(
            verus,
            out,
            name,
            generate({**kernel, "term.rs": altered}),
            "postcondition not satisfied",
        )
    packed = generate(kernel)
    encoding = "((k.0 as u128)<<64) | ((k.1.0 as u128)<<32) | (k.1.1 as u128)"
    if packed.count(encoding) != 2:
        raise ValueError("Review the executable and specification cache key encodings")
    verify_case(verus, out, "forget_cached_generation",
                packed.replace(encoding, "((k.0 as u128)<<64) | ((k.1.0 as u128)<<32)"),
                "assertion failed", function="key_injective")
    raw_focus = kernel["conversion.rs"]
    function = "fn weak_head_focus(node: &Term) -> Option<(TermHandle, usize)> {\n    match node {"
    altered = change(raw_focus, function, function + "\n        Term::Two => None,")
    try:
        generate({**kernel, "conversion.rs": altered})
    except ValueError as error:
        if "Cannot exclude a reachable atomic pattern" not in str(error):
            raise
        (out / "unreviewed_atomic_branch.log").write_text(
            str(error) + "\n", encoding="utf-8"
        )
    else:
        raise AssertionError("The projection erased an explicit atomic head case")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compiler", required=True, type=Path)
    p.add_argument("--verus", required=True, type=Path)
    p.add_argument("--out", type=Path, default=ROOT / ".out/atomic-driver")
    args = p.parse_args()
    check(args.verus, args.compiler, args.out)
