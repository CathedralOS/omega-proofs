"""Generate and check the bounded recursive Convert decision for scoped terms."""

import argparse
import os
import re
import subprocess
from pathlib import Path

from soundness.conversion.check import compact, one, read, replace, require
from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def parse(text, grammar):
    """Match the whole arm, returning the expressions occupying its named holes."""
    pieces = re.split(r"(@[A-Z_]+)", compact(grammar))
    pattern = "".join(
        "(?P<" + part[1:] + r">[a-zA-Z_][a-zA-Z_0-9.]*)"
        if part.startswith("@")
        else re.escape(part)
        for part in pieces
    )
    match = re.fullmatch(pattern, compact(text))
    if match is None:
        raise ValueError(f"Unsupported Rust arm: {text}")
    return match.groupdict()


LAMBDA_PAIR = "(Term::Lambda { body: lb, .. }, Term::Lambda { body: rb, .. })"
LAMBDA_ETA = "(Term::Lambda { .. }, _) | (_, Term::Lambda { .. })"


def lambda_rows(typing):
    pair, other = LAMBDA_PAIR, LAMBDA_ETA
    if typing.index(pair) >= typing.index(other):
        raise ValueError(
            "The two-lambda case must be resolved before the one-lambda case"
        )

    def row(pattern):
        return one(typing, re.escape(pattern) + r" => (\{.*?^                \})")

    stage = """{let ty=head(arena,context,@TARGET,budget,retained)?;match arena.get(ty){
        Term::Pi{domain,codomain}=>{INPUTS
        compare(terms(@FIRST,@SECOND).at(codomain,retained),None)}
        _=>Step::Complete(false),}}"""
    both = parse(row(pair), stage.replace("INPUTS", "context.bindings.push(domain);"))
    single = parse(
        row(other),
        stage.replace(
            "INPUTS",
            """
        let (body,other)=match (arena.get(left),arena.get(right)){
        (Term::Lambda{body,..},_)=>(body,@L_SOURCE),
        (_,Term::Lambda{body,..})=>(body,@R_SOURCE),
        _=>unreachable!("one lambda is present"),};
        context.bindings.push(domain);
        let lifted=shift(arena,other,0,1);
        let fresh=arena.insert(Term::Variable(0));
        let applied=arena.insert(Term::Apply{function:@FUN,argument:@ARG,});""",
        ),
    )
    stages = {
        "BOTH_TARGET": {"shared_type": "T", "left": "a", "right": "b"}[both["TARGET"]],
        "ETA_TARGET": {"shared_type": "T", "left": "a", "right": "b"}[single["TARGET"]],
        "BOTH_FIRST": both["FIRST"],
        "BOTH_SECOND": both["SECOND"],
    }
    for side, who, nodes in (
        ("L", "lb", {"left": "_witness", "right": "g"}),
        ("R", "rb", {"left": "f", "right": "_witness"}),
    ):
        other_operand = nodes[single[side + "_SOURCE"]]
        args = {"lifted": "(wk " + other_operand + ")", "fresh": "(.var 0)"}
        store = {
            "body": who,
            "applied": "(.app " + args[single["FUN"]] + " " + args[single["ARG"]] + ")",
        }
        stages[side + "_FIRST"] = store[single["FIRST"]]
        stages[side + "_SECOND"] = store[single["SECOND"]]
    return stages


def generate(src):
    typing = src["typing.rs"]
    parse(
        one(typing, r"^fn inferred_sort\(.*?-> Result<Sort, CoreError> (\{.*?^\})"),
        """{let head=weak_head_normalize(arena,context.signature(),inferred,budget)?;
        match arena.get(head){Term::Sort(sort)=>Ok(sort),_=>Err(CoreError::NotASort{
        term,actual_type:head,}),}}""",
    )
    parse(
        one(
            typing,
            r"^        fn head\(.*?-> Result<TermHandle, CoreError> (\{.*?^        \})",
        ),
        "{weak_head_normalize_retaining(arena,context.signature(),term,budget,retained)}",
    )
    require(
        typing,
        "fn terms(left: TermHandle, right: TermHandle) -> Terms {Terms {left, right}}",
    )
    require(typing, "Query {terms: self,shared_type,retained,}")
    require(
        typing,
        "fn infer(term: TermHandle, next: Work<'_>) -> Step<'_> {Step::Infer {term,next}}",
    )
    require(
        typing,
        "fn compare<'a>(query: Query<'a>, next: Option<Work<'a>>) -> Step<'a> {Step::Compare {query,next}}",
    )
    entry = parse(
        one(typing, r"Operation::Convert\(query\) => (\{.*?^                \})"),
        """{pending.push(Pending::ConversionScope{prefix:context.bindings.len(),});
        pending.push(Pending::Conversion(comparison::Work::SharedSort(query)));
        current=Operation::Infer(@INFER);continue;}""",
    )
    shared = parse(
        one(typing, r"Self::SharedSort\(query\) => (\{.*?^                    \})"),
        """{let inferred=value.require_inferred();
        let sort=inferred_sort(arena,context,query.shared_type,inferred,budget)?;
        if sort.is_strict() || arena.structurally_equal_dag(@FAST_LEFT,@FAST_RIGHT){
        Step::Complete(true)}else{
        let left=head(arena,context,@HEAD_LEFT,budget,query.retained)?;
        let right=head(arena,context,@HEAD_RIGHT,budget,query.retained)?;
        if arena.structurally_equal_dag(@EQUAL_LEFT,@EQUAL_RIGHT){Step::Complete(true)}else{
        return enter_heads(arena,context,Query{terms:Terms{@ENTER_LEFT,@ENTER_RIGHT},..query},budget,);}}}""",
    )
    variable = parse(
        one(typing, r"\(Term::Variable\(left\), Term::Variable\(right\)\) => (.*?),\n"),
        "Step::Complete(@VAR_LEFT==@VAR_RIGHT)",
    )
    app = parse(
        one(typing, r"Term::Apply \{\s*function: lf,(.*?)^                \(Term::Fst"),
        """argument:la,},Term::Apply{function:rf,argument:ra,},)=>infer(@FUNCTION,
        Work::FunctionType{functions:terms(@FN_LEFT,@FN_RIGHT),arguments:terms(@ARG_LEFT,@ARG_RIGHT),retained,},),""",
    )
    function = parse(
        one(
            typing,
            r"Self::FunctionType \{\s*functions,\s*arguments,\s*retained,\s*\} => (\{.*?^                    \})",
        ),
        """{ let function_type=value.require_inferred();
        let type_head=head(arena,context,@EXPOSE,budget,retained)?;
        match arena.get(type_head){Term::Pi{domain,..}=>compare(
        @FIRST.at(@FIRST_TYPE,retained),Some(Self::ThenCompare(@NEXT.at(@NEXT_TYPE,retained))),),
        _=>Step::Complete(false),}}""",
    )
    then = one(typing, r"Self::ThenCompare\(query\) => (\{.*?^                    \})")
    guards = {
        compact(
            "{if value.require_converted(){compare(query,None)}else{Step::Complete(false)}}"
        ): "true",
        compact(
            "{if !value.require_converted(){compare(query,None)}else{Step::Complete(false)}}"
        ): "false",
    }
    sort = parse(
        one(src["term.rs"], r"pub fn is_strict\(&self\) -> bool (\{.*?^    \})"),
        "{matches!(self,Sort::@KIND(_))}",
    )
    require(
        typing,
        "comparison::Step::Compare {query,next}=>{if let Some(next)=next{pending.push(Pending::Conversion(next));}current=Operation::Convert(query);break;}",
    )
    require(
        typing,
        "comparison::Step::Infer {term,next}=>{pending.push(Pending::Conversion(next));current=Operation::Infer(term);break;}",
    )
    require(
        typing,
        "comparison::Step::Complete(equal)=>{value=JudgmentValue::Converted(equal)}",
    )
    require(
        typing,
        "Some(Pending::ConversionScope{prefix})=>{let equal=value.require_converted();context.bindings.truncate(prefix);value=JudgmentValue::Converted(equal);}",
    )
    names = {
        "query.terms.left": "a",
        "query.terms.right": "b",
        "query.shared_type": "T",
        "left": "h",
        "right": "j",
        "lf": "f",
        "rf": "g",
        "la": "x",
        "ra": "y",
        "function_type": "F",
        "type_head": "_piHead",
        "domain": "A",
    }
    pieces = {key: names[value] for key, value in (entry | shared).items()}
    pieces.update(lambda_rows(typing))
    pieces.update({key: {"left": "i", "right": "j"}[v] for key, v in variable.items()})
    pieces.update(
        {
            "STRICT": {"Strict": ".strict", "Type": ".relevant"}[sort["KIND"]],
            "THEN_TRUE": guards[compact(then)],
            "FUNCTION": names[app["FUNCTION"]],
            "EXPOSE": names[function["EXPOSE"]],
            "FIRST_TYPE": names[function["FIRST_TYPE"]],
            "NEXT_TYPE": names[function["NEXT_TYPE"]],
            "NON_PI": "reject",
        }
    )
    for row in ("FIRST", "NEXT"):
        kind = {"arguments": "ARG", "functions": "FN"}[function[row]]
        for side in ("LEFT", "RIGHT"):
            pieces[row + "_" + side] = names[app[kind + "_" + side]]
    text = (HERE / "RecursiveDecision.lean.in").read_text(encoding="utf-8")
    for key, value in pieces.items():
        text = text.replace("@@" + key + "@@", value)
    if "@@" in text:
        raise ValueError("Missing source projection")
    return text


# Each edit still parses and changes the projected Lean expression. Compiling
# the full decision must fail in its proof of the matching input's trace.
CONTROLS = [
    (
        "different_outer_body",
        "typing.rs",
        "terms(lb, rb).at(codomain, retained)",
        "terms(lb, lb).at(codomain, retained)",
    ),
    (
        "left_eta_self",
        "typing.rs",
        "(Term::Lambda { body, .. }, _) => (body, right),",
        "(Term::Lambda { body, .. }, _) => (body, left),",
    ),
    (
        "right_eta_self",
        "typing.rs",
        "(_, Term::Lambda { body, .. }) => (body, left),",
        "(_, Term::Lambda { body, .. }) => (body, right),",
    ),
    ("eta_apply_right_variable", "typing.rs", "function: lifted,", "function: fresh,"),
    ("eta_apply_lift_to_self", "typing.rs", "argument: fresh,", "argument: lifted,"),
    (
        "eta_compare_reverse",
        "typing.rs",
        "terms(body, applied).at(codomain, retained)",
        "terms(applied, body).at(codomain, retained)",
    ),
    (
        "project_input",
        "typing.rs",
        "pending.push(Pending::Conversion(comparison::Work::SharedSort(query)));\n                    current = Operation::Infer(query.shared_type);",
        "pending.push(Pending::Conversion(comparison::Work::SharedSort(query)));\n                    current = Operation::Infer(query.terms.left);",
    ),
    (
        "strict_direction",
        "term.rs",
        "matches!(self, Sort::Strict(_))",
        "matches!(self, Sort::Type(_))",
    ),
    (
        "repeat_first_operand",
        "typing.rs",
        "|| arena.structurally_equal_dag(query.terms.left, query.terms.right)",
        "|| arena.structurally_equal_dag(query.terms.left, query.terms.left)",
    ),
    (
        "right_source",
        "typing.rs",
        "head(arena, context, query.terms.right, budget, query.retained)?;",
        "head(arena, context, query.terms.left, budget, query.retained)?;",
    ),
    (
        "right_head",
        "typing.rs",
        "if arena.structurally_equal_dag(left, right) {",
        "if arena.structurally_equal_dag(left, left) {",
    ),
    (
        "variable_source",
        "typing.rs",
        "Term::Variable(right)) => Step::Complete(left == right)",
        "Term::Variable(right)) => Step::Complete(left == left)",
    ),
    (
        "infer_right",
        "typing.rs",
        "                    lf,\n                    Work::FunctionType",
        "                    rf,\n                    Work::FunctionType",
    ),
    (
        "wrong_argument_order",
        "typing.rs",
        "arguments: terms(la, ra)",
        "arguments: terms(ra, la)",
    ),
    (
        "wrong_argument_type",
        "typing.rs",
        "arguments.at(domain, retained)",
        "arguments.at(function_type, retained)",
    ),
    (
        "use_normalized_type",
        "typing.rs",
        "functions.at(function_type, retained)",
        "functions.at(type_head, retained)",
    ),
    (
        "duplicate_function",
        "typing.rs",
        "functions: terms(lf, rf),\n                        arguments:",
        "functions: terms(lf, lf),\n                        arguments:",
    ),
    (
        "reverse_children",
        "typing.rs",
        "arguments.at(domain, retained),\n                                Some(Self::ThenCompare(functions.at(function_type, retained)))",
        "functions.at(function_type, retained),\n                                Some(Self::ThenCompare(arguments.at(domain, retained)))",
    ),
    (
        "continue_after_reject",
        "typing.rs",
        "Self::ThenCompare(query) => {\n                        if value.require_converted()",
        "Self::ThenCompare(query) => {\n                        if !value.require_converted()",
    ),
]

EXPECTED_ERRORS = {
    "different_outer_body": "Trace.bothLambda",
    "left_eta_self": "Trace.etaLeft",
    "right_eta_self": "Trace.etaRight",
    "eta_apply_right_variable": "error: Type mismatch\n  Trace.eta",
    "eta_apply_lift_to_self": "error: Type mismatch\n  Trace.eta",
    "eta_compare_reverse": "error: Type mismatch\n  Trace.eta",
    "project_input": "in the application\n  Trace.strict",
    "strict_direction": "in the application\n  Trace.strict",
    "repeat_first_operand": "SpineInference.sameTerm a b = true",
    "right_source": "Head.run mid b [] = some",
    "right_head": "SpineInference.sameTerm h j = true",
    "variable_source": "in the application\n  Trace.variable same",
    "infer_right": "Derives u Γ f ",
    "wrong_argument_order": "Trace u Γ x y A",
    "wrong_argument_type": "Trace u Γ x y A",
    "use_normalized_type": "Trace u Γ f g F",
    "duplicate_function": "Trace u Γ f g F",
    "reverse_children": "Trace u Γ x y A",
    "continue_after_reject": "args.equal true = false\nbut is expected to have type\n  args.equal true = true",
    "discard_refusal": "⊢ ¬v.left true = left",
    "change_refusal_budget": "⊢ v.left true + 1 = left ↔ v.left true = left",
}


def check(lean, compiler, out, substitution, index_typing, levels, formation_typing):
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError("Unexpected Lean version")
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(
            str(p.resolve())
            for p in (out, formation_typing, substitution, index_typing, levels)
        ),
    )

    def compile_(name, code, *, compile_module=False, failure=False):
        path = out / (name + ".lean")
        path.write_text(code, encoding="utf-8")
        args = ["-o", name + ".olean"] if compile_module else []
        result = subprocess.run(
            [lean, "-DwarningAsError=true", *args, path.name],
            check=False,
            cwd=out,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf8",
        )
        (out / (name + ".log")).write_text(result.stdout, encoding="utf-8")
        if failure:
            if not (
                result.returncode
                and "error: " in result.stdout
                and EXPECTED_ERRORS[name] in result.stdout
            ):
                raise ValueError(
                    name + " did not reject the new input derivation: " + result.stdout
                )
        elif result.returncode:
            raise RuntimeError(result.stdout)
        return " ".join(result.stdout.split())

    def generated(label, output, results):
        for result in results:
            expected = (
                "'Omega.FormationTyping."
                + label
                + result
                + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
            )
            if expected not in output:
                raise ValueError("Unexpected Lean axiom report: " + output)

    src = read(compiler)
    baseline = generate(src)
    generated(
        "RecursiveDecision.",
        compile_("RecursiveDecision", baseline, compile_module=True),
        [
            "run_trace",
            "accepted_iff",
            "accepted_generated",
            "declined_iff",
            "observed_false",
            "observed_accepted",
            "run_height",
            "run_strict_immediate",
            "run_framed_arguments",
            "run_recorded",
        ],
    )
    generated(
        "RecursiveDecision.Examples.",
        compile_("Examples", (HERE / "Examples.lean").read_text(encoding="utf8")),
        [
            "nested_execution",
            "reduction_and_limits",
            "partial_outputs",
            "observation_closed",
            "output_from_eta",
            "fresh_scope_and_budget",
        ],
    )
    for label, filename, orig, edited in CONTROLS:
        altered = dict(src)
        altered[filename] = replace(src[filename], orig, edited)
        code = generate(altered)
        if code == baseline:
            raise ValueError("Mutation did not reach the output: " + label)
        compile_(label, code, failure=True)
    for label, altered in (
        ("discard_refusal", "else none"),
        ("change_refusal_budget", "else return .inl (row.left+1)"),
    ):
        compile_(
            label, replace(baseline, "else return .inl row.left", altered), failure=True
        )
    frame_controls = [
        (
            "outer_domain_from_context",
            "context.bindings.push(domain);\n                            let lifted =",
            "context.bindings.push(shared_type);\n                            let lifted =",
        ),
        (
            "eta_fresh_index",
            "let fresh = arena.insert(Term::Variable(0));",
            "let fresh = arena.insert(Term::Variable(1));",
        ),
        (
            "eta_shift_cutoff",
            "let lifted = shift(arena, other, 0, 1);",
            "let lifted = shift(arena, other, 1, 1);",
        ),
        (
            "eta_shift_amount",
            "let lifted = shift(arena, other, 0, 1);",
            "let lifted = shift(arena, other, 0, 0);",
        ),
        (
            "eta_result_from_outer_type",
            "terms(body, applied).at(codomain, retained)",
            "terms(body, applied).at(shared_type, retained)",
        ),
    ]
    for label, orig, edited in frame_controls:
        altered = dict(src)
        altered["typing.rs"] = replace(src["typing.rs"], orig, edited)
        try:
            generate(altered)
        except ValueError as e:
            if not str(e).startswith("Unsupported Rust arm:"):
                raise
            (out / (label + ".log")).write_text(str(e), encoding="utf-8")
        else:
            raise ValueError("Changed eta frame escaped the source guard: " + label)

    # Moving the full generic lambda arm up lets it capture two-lambda inputs.
    def at_match(pattern):
        return one(
            src["typing.rs"], re.escape(pattern) + r" => \{.*?^                \}"
        )

    first, last = at_match(LAMBDA_PAIR), at_match(LAMBDA_ETA)
    row_source = replace(src["typing.rs"], last, "")
    row_source = replace(row_source, first, last + "\n                " + first)
    try:
        generate(dict(src, **{"typing.rs": row_source}))
    except ValueError as e:
        if "two-lambda case must be resolved before" not in str(e):
            raise
        (out / "eta_match_order.log").write_text(str(e), encoding="utf-8")
    else:
        raise ValueError("The generic eta case absorbed the output of two lambdas")
    print(
        f"Recursive conversion passed 22 observations, {len(CONTROLS)} input-derivation controls, "
        f"{len(frame_controls) + 1} source guard controls, and both refusal controls.",
        flush=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    for name in (
        "lean",
        "compiler",
        "out",
        "substitution",
        "index-typing",
        "levels",
        "formation-typing",
    ):
        p.add_argument("--" + name, required=True, type=Path)
    a = p.parse_args()
    check(
        a.lean.resolve(),
        a.compiler,
        a.out,
        a.substitution,
        a.index_typing,
        a.levels,
        a.formation_typing,
    )
