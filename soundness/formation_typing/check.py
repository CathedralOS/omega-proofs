"""Verify dependent function inference and closed certificates against caller keys."""

import argparse
import os
import re
import subprocess
from pathlib import Path

from soundness.closure.check_rust import exact, read_sources, unique
from soundness.conversion.check import read as conversion_sources
from soundness.conversion.check import replace
from soundness.formation_levels.check import ROOT, source
from soundness.inference_cache.check import certificate_driver, checked_body
from soundness.iota.check import source as inductive_source
from soundness.key_table.check import PSICORE
from soundness.receiver.example import run_example
from soundness.recursive_conversion.check import generate as recursive_decision
from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent


def project(typing):
    exact(
        typing,
        "let inferred = infer_type(arena, context, term, budget)?; inferred_sort(arena, context, term, inferred, budget)",
    )
    exact(
        typing,
        "let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;",
    )
    read_sort = unique(
        typing,
        r"fn inferred_sort\(.*?match arena.get\((\w+)\) \{\s*Term::Sort\(sort\) => Ok\(sort\),",
    )
    exact(
        typing,
        """Term::Pi { domain, codomain } => { pending.push(Pending::FormationDomain {
          formation: Formation::Pi, domain, codomain, }); current = Operation::Infer(domain); continue; }""",
    )
    exact(
        typing,
        """let domain_sort = inferred_sort(arena, &context, domain, inferred, budget)?;
          let prefix = context.bindings.len(); context.bindings.push(domain);
          pending.push(Pending::FormationCodomain { formation, codomain, domain_sort, prefix, });
          current = Operation::Infer(codomain); break;""",
    )
    exact(
        typing,
        """let codomain_sort = inferred_sort(arena, &context, codomain, inferred, budget)?;
          context.bindings.truncate(prefix);""",
    )
    left, right = unique(
        typing, r"let level = (\w+).level\(\).maximum\((\w+).level\(\)\);"
    )
    kind = unique(
        typing,
        r"Formation::Pi => match (\w+) \{\s*Sort::Strict\(_\) => Sort::Strict\(level\),\s*Sort::Type\(_\) => Sort::Type\(level\),",
    )
    exact(
        typing,
        "inferred = arena.insert(Term::Sort(sort)); } Pending::Layer { layer, domain } =>",
    )
    exact(typing, "Term::Variable(index) => context .lookup(arena, index)")
    exact(
        typing,
        """check_level(context.level_arity(), &sort.level())?;
          let level = sort.level().successor().ok_or(CoreError::LevelOverflow)?;
          Ok(arena.insert(Term::Sort(Sort::Type(level))))""",
    )
    exact(
        typing,
        """Term::Lambda { domain, body } => {
        pending.push(Pending::LambdaDomain { domain, body }); current = Operation::Infer(domain); continue; }""",
    )
    exact(
        typing,
        """Pending::LambdaDomain { domain, body } => {
        inferred_sort(arena, &context, domain, inferred, budget)?; let prefix = context.bindings.len();
        context.bindings.push(domain); pending.push(Pending::LambdaBody { domain, prefix });
        current = Operation::Infer(body); break; }""",
    )
    body_type = unique(
        typing,
        r"Pending::LambdaBody \{ domain, prefix \} => \{\s*context.bindings.truncate\(prefix\);\s*inferred = arena.insert\(Term::Pi \{\s*domain,\s*codomain: (\w+),",
    )
    level = {"domain_sort": "d", "codomain_sort": "c"}
    tags = {
        "BODY_TYPE": {"inferred": "bodyType", "body": "b"}[body_type],
        "KIND": {"domain_sort": "_kd", "codomain_sort": "kc"}[kind],
        "SORT_NODE": {"head": "_head", "inferred": "ty"}[read_sort],
        "LHS": level[left],
        "RHS": level[right],
    }
    generated = (HERE / "FormationInfer.lean.in").read_text(encoding="utf8")
    for label, operand in tags.items():
        generated = replace(generated, "@@" + label + "@@", operand)
    return generated


def application(typing):
    exact(
        typing,
        """Term::Apply { function, argument } => {
        pending.push(Pending::ApplyFunction { function, argument }); current = Operation::Infer(function); continue; }""",
    )
    exact(
        typing,
        """Pending::ApplyFunction { function, argument } => {
        let head = weak_head_normalize(arena, context.signature(), inferred, budget,)?;
        let Term::Pi { domain, codomain } = arena.get(head) else""",
    )
    exact(
        typing,
        """pending.push(Pending::ApplyArgument { domain, codomain, argument, });
        current = Operation::Infer(argument); break;""",
    )
    exact(
        typing,
        """Pending::ApplyArgument { domain, codomain, argument, } => {
        pending.push(Pending::ApplyDomain { domain, codomain, argument, argument_type: inferred, });
        current = Operation::Infer(domain); break; }""",
    )
    before, actual, expected = unique(
        typing,
        r"Pending::ApplyDomain \{\s*domain,\s*codomain,\s*argument,\s*argument_type,\s*\} => \{(.*?)let query =\s*comparison::Query::ordinary\((\w+), (\w+), shared_type\);",
    )
    exact(
        before,
        "let domain_sort = inferred_sort(arena, &context, domain, inferred, budget)?; let shared_type = arena.insert(Term::Sort(domain_sort));",
    )
    checked, result = unique(
        typing,
        r"Compared::Argument \{\s*domain,\s*codomain,\s*argument,\s*argument_type,\s*\} => \{(.*?)value =\s*JudgmentValue::Inferred\((substitute\(arena, codomain, argument\)|argument)\);",
    )
    exact(
        checked,
        "if !equal { return Err(CoreError::ArgumentTypeMismatch { expected: domain, actual: argument_type, }); }",
    )
    code = (HERE / "Ordinary.lean.in").read_text(encoding="utf8")
    names = {"domain": "A", "argument_type": "typeOfArg"}
    return replace(
        replace(
            replace(code, "@@ACTUAL@@", names[actual]), "@@EXPECTED@@", names[expected]
        ),
        "@@RETURN@@",
        "plug a B" if result.startswith("substitute(") else "a",
    )


def certificate_entry(typing, receiver):
    # A return before the witness check must break the source audit even if
    # the later code remains. The cache proof owns the callee's complete body.
    entry = unique(receiver, r"^(pub fn verify_mathematical_certificate\(.*?^\})")
    checked_body(
        entry,
        """pub fn verify_mathematical_certificate(
        arena: &mut TermArena, certificate: &MathematicalCertificate,
        budget: &mut Budget,) -> Result<(), CoreError> {
        let certificate = batch::share_certificate_in_place(arena, certificate)?;
        let signature = check_signature(arena, &certificate.signature, budget)?;
        crate::typing::check_certificate_context(arena,
            Context::with_level_arity(certificate.level_arity).with_signature(signature),
            &certificate.context, certificate.term, certificate.expected, budget,) }""",
        "public single-certificate",
    )
    exact(
        typing,
        """pub(crate) fn check_certificate_context(arena: &mut TermArena,
        mut context: Context, bindings: &[TermHandle], term: TermHandle,
        expected: TermHandle, budget: &mut Budget,) -> Result<(), CoreError> {""",
    )
    certificate_driver(typing)
    exact(typing, "pub(crate) use judgments::check_certificate_context;")
    exact(
        typing,
        """pub fn with_level_arity(level_arity: u32) -> Self {
            Self { bindings: Vec::new(), level_arity, signature: Signature::new(), } }""",
    )
    exact(
        typing,
        """pub fn with_signature(&self, signature: Signature) -> Context {
            Context { bindings: self.bindings.clone(), level_arity: self.level_arity, signature, } }""",
    )
    exact(
        typing,
        """fn drive_in_context<'a>(arena: &mut TermArena, context: &Context,
            operation: Operation<'a>, budget: &mut Budget, inferred_types: &mut InferredTypes,
        ) -> Result<JudgmentValue, CoreError> {
            let mut context = context.clone(); let mut pending = Vec::new();
            let mut current = operation; loop {
            if let Operation::Infer(term) = &current {
                let term = *term;
                let scope = if arena.required_bindings(term) == Some(0) {
                    InferenceScope(0)
                } else { inferred_types.scope(&context) };
                if let Some(&ty) = inferred_types.types.get(&(scope, term)) {
                    current = Operation::ReusedInference(ty);
                } else { pending.push(Pending::RememberInference { scope, term }); }
            }
            let mut value = match current {
                Operation::ReusedInference(ty) => JudgmentValue::Inferred(ty),""",
    )


def certificate_entry_controls(typing, receiver):
    caller = unique(receiver, r"^(pub fn verify_mathematical_certificate\(.*?^\})")
    driver = unique(
        typing, r"^(    pub\(crate\) fn check_certificate_context\(.*?^    \})"
    )
    checks = (
        (
            "wrong-level-arity",
            caller,
            "with_level_arity(certificate.level_arity)",
            "with_level_arity(0)",
        ),
        (
            "unchecked-signature",
            caller,
            ".with_signature(signature)",
            ".with_signature(Signature::new())",
        ),
        (
            "swapped-witness-and-goal",
            caller,
            "certificate.term,\n        certificate.expected,",
            "certificate.expected,\n        certificate.term,",
        ),
        (
            "swapped-driver-parameters",
            driver,
            "term: TermHandle,\n        expected: TermHandle,",
            "expected: TermHandle,\n        term: TermHandle,",
        ),
        (
            "reverse-bindings",
            driver,
            "for &binding in bindings {",
            "for &binding in bindings.iter().rev() {",
        ),
        (
            "extend-before-sort",
            driver,
            "inferred_sort(arena, &context, binding, ty, budget)?;\n            context.bindings.push(binding);",
            "context.bindings.push(binding);\n            inferred_sort(arena, &context, binding, ty, budget)?;",
        ),
        (
            "unchecked-binding",
            driver,
            "inferred_sort(arena, &context, binding, ty, budget)?;",
            "",
        ),
        (
            "infer-another-binding",
            driver,
            "Operation::Infer(binding),",
            "Operation::Infer(expected),",
        ),
        (
            "reset-final-cache",
            driver,
            "Operation::Check { term, expected },\n            budget,\n            &mut inferred,",
            "Operation::Check { term, expected },\n            budget,\n            &mut InferredTypes::under(&context),",
        ),
        (
            "missing-check-result",
            driver,
            ".map(JudgmentValue::require_checked)",
            ".map(|_| ())",
        ),
    )
    for name, wrapper, before, after in checks:
        changed = replace(wrapper, before, after)
        if wrapper is caller:
            inputs = typing, replace(receiver, caller, changed)
        else:
            inputs = replace(typing, driver, changed), receiver
        try:
            certificate_entry(*inputs)
        except ValueError:
            continue
        raise ValueError(
            f"Certificate entry source control passed unexpectedly: {name}"
        )


def certificate(typing, receiver):
    certificate_entry(typing, receiver)
    exact(
        typing,
        """Operation::Check { term, expected } => {
        pending.push(Pending::CheckExpected { term, expected }); current = Operation::Infer(expected); continue; }""",
    )
    exact(
        typing,
        """Pending::CheckExpected { term, expected } => {
        let sort = inferred_sort(arena, &context, expected, inferred, budget)?;
        current = Operation::CheckFormed { term, expected, sort: Some(sort), }; break; }""",
    )
    exact(
        typing,
        """if let Term::Lambda { domain, body } = arena.get(term) {
        let head = weak_head_normalize(arena, context.signature(), expected, budget)?;
        if let Term::Pi { domain: expected_domain, codomain, } = arena.get(head) {
        pending.push(Pending::CheckLambdaDomain { domain, body, expected_domain, codomain, });
        current = Operation::Infer(expected_domain); continue; } }""",
    )
    exact(
        typing,
        """let domain_sort = inferred_sort(arena, &context, expected_domain, inferred, budget,)?;
        let shared_domain = arena.insert(Term::Sort(domain_sort));
        pending.push(Pending::CheckLambdaAnnotation { domain, body, expected_domain, codomain, shared_domain, });""",
    )
    condition = unique(
        typing,
        r"if (arena\.structurally_equal\(domain, expected_domain\)|true) \{\s*value = JudgmentValue::Checked;\s*continue;\s*\}\s*current = Operation::Check \{\s*term: domain,\s*expected: shared_domain,",
    )
    exact(
        typing,
        """value.require_checked(); let query = comparison::Query::ordinary(domain, expected_domain, shared_domain);
        pending.push(Pending::Compared(Compared::Annotation { domain, body, expected_domain, codomain, }));
        current = Operation::Convert(query);""",
    )
    exact(
        typing,
        """if !equal { return Err(CoreError::TypeMismatch { expected: expected_domain, actual: domain, }); }
        context.bindings.push(domain); current = Operation::Check { term: body, expected: codomain, };""",
    )
    exact(
        typing,
        """let shared_type = arena.insert(Term::Sort(expected_sort));
        pending.push(Pending::CheckActual { expected, shared_type, }); current = Operation::Infer(term);""",
    )
    exact(
        typing,
        """let query = comparison::Query::ordinary(inferred, expected, shared_type);
        pending.push(Pending::Compared(Compared::Check { expected, actual: inferred, }));
        current = Operation::Convert(query);""",
    )
    exact(
        typing,
        """Compared::Check { expected, actual } => {
        if !equal { return Err(CoreError::TypeMismatch { expected, actual }); }
        value = JudgmentValue::Checked; continue; }""",
    )
    exact(
        typing,
        """Some(Pending::CheckScope { prefix }) => { value.require_checked();
        context.bindings.truncate(prefix); value = JudgmentValue::Checked; }""",
    )
    model = (HERE / "FunctionCertificate.lean.in").read_text(encoding="utf8")
    return replace(
        model, "@@SAME_ANNOTATION@@", "true" if condition == "true" else "sameTerm A D"
    )


# Dependencies are checked for each theorem, including examples and controls.
# '+' adds Quot.sound, '*' adds Classical.choice and Quot.sound.
REPORTS = {
    "LevelScope": (
        "",
        "scoped_typing scope_of_formed_context scoped_sub +head_scoped scoped_ext",
    ),
    "Regularity": (
        "",
        "+Example.polymorphic_identity +Example.malformed_lookup +lookup_sorted +regularity +inferred_lambda",
    ),
    "Declarative": ("Declarative.", "+substitute +from_original"),
    "DeclarativeRegularity": (
        "Declarative.",
        "Derives.scope Formed.scope +of_original +Formed.lookup pi_parts +regularity +lambda_of_inferred",
    ),
    "FormationInfer": (
        "",
        "+successful_sort scope_check +sort_correct +infer_correct +infer_sort_correct",
    ),
    "FormationTrace": ("", "sort_observation infer_trace"),
    "PiEquality": (
        "PiEquality.",
        "+Parallel.substitute +diamond +confluence +equal_join +pi_injective +univ_injective +different_domain_kinds",
    ),
    "SubjectReduction": (
        "Declarative.",
        "+wh_preserves +steps_preserve +head_preserves",
    ),
    "Ordinary": ("Ordinary.", "+application_typed +engine_sound"),
    "ConversionDecision": (
        "ConversionDecision.",
        "+Trace.equal +Trace.remaining_le decision_trace +decision_sound +ordinary_engine_sound Example.shared_fuel Example.congruence_and_limits",
    ),
    "EngineExample": (
        "EngineExample.",
        "+formed_context +application_checked spent_budget wrong_domain dependent_domain",
    ),
    "ConstructorSort": (
        "",
        "asSort_literal variable_leaf telescope_sort +admitted_cursor",
    ),
    "SpineInference": (
        "SpineInference.",
        "*term_equal *spine_sound *other_sound Example.signature_formed *Example.dependent_argument *Example.telescope_sort *Example.wrong_operand_refused",
    ),
    "ConstructorExample": (
        "Example.",
        "*typed_hidden_annotation *application_leaf signature_formed *constructor_selected *wrong_witness_refused hidden_context_formed *shared_sort_budget",
    ),
    "FunctionCertificate": (
        "Certificate.",
        "*Example.identity_received *Example.changed_request_refused *Example.unformed_annotation_refused *check_sound *exact_closed_request",
    ),
    "CertificateKeys": (
        "CertificateKeys.",
        "tree_injective *roots_read *write_closed *read_closed *checked_original_roots *checked_packet_at_requested_key *Example.identity_packet *Example.changed_key_refused Example.scoped_nodes",
    ),
    "TypeUniqueness": ("Declarative.", "+type_unique +application_parts"),
    "ApplicationAgreement": (
        "Declarative.",
        "+agree_heads +Equal.plug_arg +Agree.right_type +agree_applications",
    ),
    "ParallelPreservation": (
        "ParallelPreservation.", "+same_scope +parallel_preserves +equal_agree +sort_kind",
    ),
    "TypedEta": (
        "FunctionEta.",
        "Converts.typed +cancel_fresh +fresh_typed +body_typed +expand +from_bodies",
    ),
    "FunctionEta": (
        "FunctionEta.",
        "*public_sound *refuses_untyped +relevant_type_cannot_trigger_strict",
    ),
    "Contextual": ("Contextual.", "+same_typed +has_sorted"),
    "Coherence": ("Coherence.", "+instantiate +identity +native_push +extend"),
    "ContextSubstitution": (
        "",
        "+FunctionEta.fresh_substitute +FunctionEta.Converts.substitute +Contextual.Judgment.substitute +Contextual.Judgment.weakenTyping +Contextual.Judgment.weakenConversion +Contextual.Judgment.fresh +Contextual.Judgment.typedEta",
    ),
    "BinderTransport": ("BinderTransport.", "+native_identity_domain +contextual_identity +strict_fiber_binder"),
    "DependentRules": (
        "DependentRules.",
        "of_contextual +substitute +under_converted_domain typed_sides +eta_expansion +pi_instantiations +strict_dependent_body",
    ),
    "DependentPiInversion": (
        "DependentPiInversion.",
        "+core_components +index_image +term_image +contextual_instance +path_invert +transport_body +eta_indexed_pis +strict_indexed_pis strict_sort_obligation",
    ),
    "DependentRegularity": (
        "DependentRules.",
        "pi_formation +instantiate +regularity +Related.identity +Related.extend +Related.pi_instances",
    ),
    "ProductSelector": (
        "ProductSelector.",
        "+cannot_inspect_products +no_domain_selector +no_constant_codomain_selector example_products_formed",
    ),
    "ContextualReduction": ("ContextualReduction.", "+reduce_step +reduce_head"),
    "ProductSeparation": (
        "ProductSeparation.",
        "+presents_product +typed_family_preserves *components_or_crossing +ordinary_strict_disjoint +ordinary_function_disjoint *invert_of_type_shape",
    ),
    "UniverseSeparation": (
        "UniverseSeparation.",
        "sort_origin_iff *cross_kind_iff_cut collapse_inhabitants +collapse_generic +generic_iff_all +generic_collapses_lower raw_substitution_collapses",
    ),
    "NeutralConversion": ("NeutralConversion.", "*spine_sound *public_sound"),
    "RecursiveDecision": (
        "RecursiveDecision.",
        "*run_trace *accepted_iff *accepted_generated *declined_iff *observed_false *observed_accepted *run_height *run_strict_immediate *run_framed_arguments *run_recorded",
    ),
    "NeutralOrigin": (
        "NeutralOrigin.",
        "neutral_route Route.common_origin +Route.strict_result *run_neutral_route *run_function_path *run_native_spine +normalized_application *run_exposed_spine *Examples.actual_strict_argument *Examples.actual_eta_argument",
    ),
    "TypeArgument": (
        "TypeArgument.",
        "+recorded_pi *run_type_argument +prior_type_equal +argument_components +family_head_not_eta +strict_cannot_return_type +producer_origin +prior_type_transport +supplied_family +supplied_family_at_eta *Examples.actual_transport +Examples.domains_differ *Examples.later_argument_controls *Examples.specialization_loses_trace *Examples.skipped_normalization",
    ),
    "FunctionBodies": (
        "RecursiveDecision.",
        "+atAlignedDomain +fromNativeBodies +fromFunctionBodies +fromContextualBodies",
    ),
    "TraceAnalysis": (
        "RecursiveDecision.",
        "+Trace.ordinary *Trace.typed_or_transport *Trace.sound *run_sound +strictApplication +Trace.direct_sound *run_sound_through_two",
    ),
    "ContextApplication": (
        "RecursiveDecision.",
        "*contextualApplication +recordedApplication_advances +function_bodies_across_domains +function_bodies_at_pi_instances",
    ),
    "TraceReplay": ("RecursiveDecision.", "*replayApplications +Trace.spine_sound +Trace.composed_sound"),
    "RecursiveSoundness": (
        "RecursiveDecision.",
        "*judgeAt *judgeAt_unequal *judgeAt_proved_through_two *judgeAt_proved_on_spine *completed_spine_under_binder *judgeAt_proved_on_composed *run_sound_at_pi_instances",
    ),
    "SubstitutionExposure": (
        "RecursiveDecision.",
        "+substituted_children +exposed_children_of_inversion *recorded_substituted_children",
    ),
    "RecursiveResidual": (
        "RecursiveDecision.",
        "*run_sound_from_heterogeneous_children *run_sound_at_contextual_instances *run_sound_after_substituting_head",
    ),
    "NeutralTransport": (
        "NeutralTransport.",
        "+recover_prefix *run_neutral_sound *run_sound_from_products_and_bodies +common_head_distinct_native_types",
    ),
    "ContextualTrace": ("ContextualTrace.", "*run_sound_of_product_inversion"),
    "FunctionEtaCertificate": (
        "FunctionEtaCertificate.",
        "*compareTypes_refuses *check_closed_sound *exact_closed_request",
    ),
    "FunctionEtaKeys": ("FunctionEtaCertificate.", "*packet_sound"),
    "AuthorizedDeclarations": (
        "AuthorizedDeclarations.",
        "*Example.invalid_prefix *check_sound Derives.interpret *packet_sound *observed_derives *exact_requested",
    ),
    "EtaShift": ("EtaShift.", "Lift.unique +weakening +applied_handle"),
    "TypedSubstitution": (
        "",
        "+FunctionEtaCertificate.Checked.regularity +FunctionEtaCertificate.Checked.substitute",
    ),
}


def check(lean, compiler, out, substitution, index_typing, levels, key_modules):
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError("Unexpected Lean version")
    _, typing = source(compiler)
    exact(
        typing,
        """(Term::Apply { function: lf, argument: la, }, Term::Apply { function: rf, argument: ra, },)
        => infer(lf, Work::FunctionType { functions: terms(lf, rf), arguments: terms(la, ra), retained, },),""",
    )
    exact(
        typing,
        """let function_type = value.require_inferred();
        let type_head = head(arena, context, function_type, budget, retained)?;
        match arena.get(type_head) { Term::Pi { domain, .. } => compare(arguments.at(domain, retained),
        Some(Self::ThenCompare(functions.at(function_type, retained))),), _ => Step::Complete(false), }""",
    )
    inductive = inductive_source(compiler)
    exact(inductive, "infer_sort(arena, &ctx, ctor_decl.ty, budget)?;")
    wire_blob = "28f37f812b8ffa50423f5a3af51187543a498b80"
    for args in (
        ["rev-parse", "HEAD:" + PSICORE.as_posix()],
        ["hash-object", "--path", PSICORE, PSICORE],
    ):
        if (
            subprocess.check_output(["git", "-C", compiler, *args], text=True).strip()
            != wire_blob
        ):
            raise ValueError("Review the term rows used in closed certificates")
    wire = (compiler / PSICORE).read_text(encoding="utf8")
    for operation in (
        "Term::Variable(index) => { node.u8(1); node.u32(index); }",
        "1 => Term::Variable(reader.u32()?), 2 => Term::Sort(decode_sort(reader)?),",
        "Term::Sort(sort) => { node.u8(2); encode_sort(node, sort)?; }",
        "3 => Pi { domain, codomain }, 4 => Lambda { domain, body }, 5 => Apply { function, argument },",
        "1 => Sort::Type(decode_level(reader)?), 2 => Sort::Strict(decode_level(reader)?),",
        "20 => Term::Constant { declaration: reader.u32()?, levels: decode_counted(reader, decode_level)?, },",
    ):
        exact(wire, operation)
    out.mkdir(parents=True, exist_ok=True)
    env = dict(
        os.environ,
        LEAN_PATH=os.pathsep.join(
            str(p.resolve())
            for p in (out, substitution, index_typing, levels, key_modules)
        ),
    )
    # Selection imports the earlier recursor modules through Declared.
    # Use the imported artifacts of this same verification directory.
    for directory in (
        "telescope",
        "iota-formation",
        "iota",
        "iota-hypothesis",
        "iota-family-type",
    ):
        env["LEAN_PATH"] += os.pathsep + str(
            (index_typing.parent / directory).resolve()
        )

    prefix = "Omega.FormationTyping."

    def run(name, code, expected_failure=None):
        (out / (name + ".lean")).write_text(code, encoding="utf8")
        result = subprocess.run(
            [lean, "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
            cwd=out,
            env=env,
            capture_output=True,
            encoding="utf8",
            check=False,
        )
        report = result.stdout + result.stderr
        (out / (name + ".log")).write_text(report, encoding="utf8")
        if expected_failure:
            if not result.returncode or not re.search(
                rf"'{re.escape(prefix + expected_failure)}' depends on axioms: \[[^\]]*\bsorryAx\b",
                report,
            ):
                raise ValueError(
                    f"Expected {name} to fail at {expected_failure}:\n{report}"
                )
            return
        namespace, decls = REPORTS[name]
        expected = []
        for decl in decls.split():
            ax = (
                "propext, Classical.choice, Quot.sound"
                if decl.startswith("*")
                else "propext, Quot.sound"
                if decl.startswith("+")
                else "propext"
            )
            expected.append(
                f"'{prefix + namespace + decl.lstrip('+*')}' depends on axioms: [{ax}]"
            )
        if result.returncode or " ".join(report.split()) != " ".join(expected):
            raise ValueError(f"Unexpected proof report for {name}:\n{report}")

    receiver = read_sources(compiler)["certificate.rs"]
    certificate_entry_controls(typing, receiver)
    generated = {
        "FormationInfer": project(typing),
        "Ordinary": application(typing),
        "FunctionCertificate": certificate(typing, receiver),
        "RecursiveDecision": recursive_decision(conversion_sources(compiler)),
        **{
            name: (HERE.parent / "recursive_conversion" / (name + ".lean")).read_text(
                encoding="utf8"
            )
            for name in (
                "NeutralOrigin",
                "TypeArgument",
                "FunctionBodies",
                "TraceAnalysis",
                "ContextApplication",
                "TraceReplay",
                "RecursiveSoundness",
                "RecursiveResidual",
                "NeutralTransport",
                "ContextualTrace",
                "SubstitutionExposure",
            )
        },
    }
    for name in REPORTS:
        run(
            name,
            generated[name]
            if name in generated
            else (HERE / (name + ".lean")).read_text(encoding="utf8"),
        )
    authorized = (HERE / "AuthorizedDeclarations.lean").read_text(encoding="utf8")
    for name, old, new, theorem in (
        ("IgnoreDefinitionEdge", "| some b => roots rows b", "| some _ => []", "observed_derives"),
        ("IgnoreDeclarationGrants", "if approved rows w grants then", "if true then", "check_sound"),
        ("AcceptDifferentCallerKey", "if incoming ≠ caller then", "if incoming ≠ incoming then", "packet_sound"),
    ):
        run(name, replace(authorized, old, new), "AuthorizedDeclarations." + theorem)
    compiled = run_example(compiler, out, "authorized_declarations")
    if "Seven ordinary certificate decisions matched." not in compiled.splitlines():
        raise ValueError(f"Unexpected compiled declaration decisions:\n{compiled}")
    (out / "ordinary-declarations.log").write_text(compiled, encoding="utf8")
    for name, old, new, failed in (
        (
            "DomainRelevance",
            "Formation::Pi => match codomain_sort",
            "Formation::Pi => match domain_sort",
            "infer_correct",
        ),
        (
            "OmitDomainUniverse",
            "domain_sort.level().maximum(codomain_sort.level())",
            "codomain_sort.level().maximum(codomain_sort.level())",
            "infer_correct",
        ),
    ):
        run(name, project(replace(typing, old, new)), failed)
    start = typing.index("Compared::Argument {", typing.index("if !equal"))
    stop = typing.index("Compared::Annotation {", start)
    bad_apply = (
        typing[:start]
        + replace(
            typing[start:stop],
            "JudgmentValue::Inferred(substitute(arena, codomain, argument));",
            "JudgmentValue::Inferred(argument);",
        )
        + typing[stop:]
    )
    run("ReturnArgumentAsType", application(bad_apply), "Ordinary.application_typed")
    bad_annotation = replace(
        typing, "if arena.structurally_equal(domain, expected_domain)", "if true"
    )
    run(
        "SkipAnnotationCheck",
        certificate(bad_annotation, receiver),
        "Certificate.Example.unformed_annotation_refused",
    )
    run(
        "IgnoreRequestedTheorem",
        replace(
            generated["FunctionCertificate"],
            "if sameTerm request attached then",
            "if sameTerm attached attached then",
        ),
        "Certificate.Example.changed_request_refused",
    )
    keys = (HERE / "CertificateKeys.lean").read_text(encoding="utf8")
    run(
        "IgnoreCallerBytes",
        replace(
            keys, "if suppliedKey ≠ callerKey then", "if suppliedKey ≠ suppliedKey then"
        ),
        "CertificateKeys.checked_packet_at_requested_key",
    )
    equality = (HERE / "PiEquality.lean").read_text(encoding="utf8")
    lift = (HERE / "EtaShift.lean").read_text(encoding="utf8")
    run(
        "UnchangedLambdaCutoff",
        replace(
            lift,
            "| lam : Lift d a a' → Lift (d+1) b b'",
            "| lam : Lift d a a' → Lift d b b'",
        ),
        "EtaShift.weakening",
    )
    run(
        "DemandIdenticalPiDomains",
        replace(equality, ": Equal A C ∧ Equal B D := by", ": A = C ∧ Equal B D := by"),
        "PiEquality.pi_injective",
    )
    coherence = (HERE / "Coherence.lean").read_text(encoding="utf8")
    rules = (HERE / "DependentRules.lean").read_text(encoding="utf8")
    separation = (HERE / "ProductSeparation.lean").read_text(encoding="utf8")
    run(
        "RequireFunctionAndArgumentChanges",
        replace(
            separation,
            "(¬ (Declarative.Equal f g ∧ Declarative.Equal a b))",
            "(¬ (Declarative.Equal f g ∨ Declarative.Equal a b))",
        ),
        "ProductSeparation.components_or_crossing",
    )
    run(
        "SwapEtaOperandsUnderFreshBinder",
        replace(generated["ContextualTrace"], "st child b a", "st child a b"),
        "ContextualTrace.run_sound_of_product_inversion",
    )
    run(
        "SubstituteLeftArgumentIntoBothResults",
        replace(generated["NeutralTransport"],
                "have result : EqD u Γ (plug x B) (plug y S)",
                "have result : EqD u Γ (plug x B) (plug x S)"),
        "NeutralTransport.run_sound_from_products_and_bodies",
    )
    run(
        "SkipUnrecognizedHeterogeneousChildren",
        replace(generated["RecursiveResidual"], ".composed = false → fns.usesTypedEquality",
                ".composed = true → fns.usesTypedEquality"),
        "RecursiveDecision.run_sound_from_heterogeneous_children",
    )
    run(
        "InstantiateBothBodiesOnTheLeft",
        replace(rules, "(opened_family τ)", "(opened_family σ)"),
        "DependentRules.pi_instantiations",
    )
    run(
        "DemandNativeSubstitutions",
        replace(
            rules,
            "(h : Environment u Γ Δ σ) :\n    Derivation u Δ (c.substitute σ)",
            "(h : TypedEnvironment u Γ Δ σ) :\n    Derivation u Δ (c.substitute σ)",
        ),
        "DependentRules.under_converted_domain",
    )
    run(
        "OverrideCompletedRefusal",
        replace(
            (HERE / "FunctionEtaCertificate.lean").read_text(encoding="utf8"),
            "| .unequal _ _ => none",
            "| .unequal _ _ => remaining ()",
        ),
        "FunctionEtaCertificate.compareTypes_refuses",
    )
    run(
        "DiscardFunctionObligation",
        replace(
            generated["TraceAnalysis"],
            "args.needsTransport ∨ fns.needsTransport",
            "args.needsTransport ∨ False",
        ),
        "RecursiveDecision.Trace.typed_or_transport",
    )
    run(
        "ExtendDepthWithoutATransportProof",
        replace(
            generated["TraceAnalysis"], "(limit : depth ≤ 2)", "(limit : depth ≤ 3)"
        ),
        "RecursiveDecision.run_sound_through_two",
    )
    run(
        "KeepOldDomainAfterApplying",
        replace(
            generated["TraceReplay"],
            "let ⟨m,.pi _ body⟩ ← fns.spineTelescope | none",
            "let ⟨m,.pi dom _⟩ ← fns.spineTelescope | none\n    let body := wk dom",
        ),
        "RecursiveDecision.Trace.spine_sound",
    )
    run(
        "SpecializeAtLeftTypeAlone",
        replace(
            generated["TraceReplay"],
            "termEquality steps R L c.fuel",
            "termEquality steps L L c.fuel",
        ),
        "RecursiveDecision.replayApplications",
    )
    run(
        "UseOldBinderForBothSides",
        replace(
            generated["FunctionBodies"],
            "(.pi same (.beta .refl))",
            "(.pi (.beta .refl) (.beta .refl))",
        ),
        "RecursiveDecision.atAlignedDomain",
    )
    run(
        "CloseRightLambdaAtReversedTypes",
        replace(generated["FunctionBodies"], "(.symm types) sortL", "types sortL"),
        "RecursiveDecision.fromNativeBodies",
    )
    run(
        "UseLeftResultForRightApplication",
        replace(
            generated["ContextApplication"],
            "let D := sub (upS c.rhs) B",
            "let D := sub (upS c.lhs) B",
        ),
        "RecursiveDecision.contextualApplication",
    )
    run(
        "UseUnrelatedStrictDomain",
        replace(
            generated["ContextApplication"],
            "termEquality steps L Q fuel",
            "termEquality steps L L fuel",
        ),
        "RecursiveDecision.contextualApplication",
    )
    run(
        "UseLeftBodyForRightExpansion",
        replace(generated["FunctionBodies"], "(r.beta b)", "(l.beta a)"),
        "RecursiveDecision.fromContextualBodies",
    )
    run(
        "ReverseProofTransport",
        replace(
            generated["TraceReplay"],
            "(.convert (.base tb) (.symm types) sort)",
            "(.convert (.base tb) types sort)",
        ),
        "RecursiveDecision.replayApplications",
    )
    run(
        "ReplaceEarlierBindings",
        replace(coherence, ":= Fin.cases x σ", ":= Fin.cases x (fun _ => x)"),
        "Coherence.instantiate",
    )
    # Replace shared fuel with the original input in the executable model.
    # Check the independent trace of a success, including the second child's input.
    trace = (HERE / "FormationTrace.lean").read_text(encoding="utf8")
    altered = replace(
        project(typing),
        "let (kc,c,left) ← asSort (infer ops u (.ext Γ A) B afterDomain)",
        "let (kc,c,left) ← asSort (infer ops u (.ext Γ A) B fuel)",
    ).replace("(_kd,d,afterDomain) ←", "(_kd,d,_afterDomain) ←")
    run(
        "ReuseSpentUnit",
        altered + "\n" + replace(trace, "import FormationInfer", ""),
        "infer_trace",
    )
    from soundness.consistency.check import check as check_consistency
    from soundness.primitive_empty.check import check as check_primitive_empty
    from soundness.dependent_pairs.check import check as check_dependent_pairs
    from soundness.strengthening.contextual_check import check as check_contextual_grants
    from soundness.strengthening.grant_consistency_check import check as check_grant_consistency

    module_dirs = [Path(d) for d in env["LEAN_PATH"].split(os.pathsep)]
    grants = out / "contextual-grants"
    check_contextual_grants(lean, grants, module_dirs)
    consistency = out / "consistency"
    check_consistency(lean, consistency, module_dirs)
    check_grant_consistency(lean, compiler, out / "grant-consistency", [grants, consistency, *module_dirs])
    check_primitive_empty(lean, compiler, out / "primitive-empty", [consistency, *module_dirs])
    check_dependent_pairs(lean, compiler, out / "dependent-pairs", [consistency, *module_dirs])
    print(
        "Verified dependent inference, typed conversion, and caller-keyed certificates with ordinary declaration grants. "
        "Targeted changes failed their named proofs. Ten certificate entry changes failed the source checks.",
        flush=True,
    )

    return [out / "grant-consistency", grants, consistency, *module_dirs]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    p.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    p.add_argument("--out", type=Path, default=ROOT / ".out/formation-typing")
    for flag, directory in (
        ("substitution", "term-substitution"),
        ("index-typing", "index-typing"),
        ("levels", "formation-levels"),
        ("key-modules", "binder-conversion"),
    ):
        p.add_argument("--" + flag, type=Path, default=ROOT / ".out" / directory)
    a = p.parse_args()
    check(
        a.lean,
        a.compiler,
        a.out,
        a.substitution,
        a.index_typing,
        a.levels,
        a.key_modules,
    )
