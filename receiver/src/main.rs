mod integer_theory;
mod statements;

use statements::{Contract, Port};
use std::error::Error;
use std::path::Path;

use mathematical_kernel::{
    Budget, CoreError, MathematicalCertificate, TermArena, TermHandle,
    certificate_assumption_closure, verify_mathematical_certificate,
};
use proof_admission::{BoundedImplicationType, denote_bounded_implication_type};
use semantic_vocabulary::{ProofTerm, Proposition};
use terminal_codec::{
    CanonicalTerminalArtifact, decode_mathematical_certificate, theorem_citation_context,
    theorem_implication_key, validate_theorem_evidence,
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn expected_type(contract: &Contract, statement: &Proposition) -> Result<BoundedImplicationType> {
    denote_bounded_implication_type(
        &contract.subjects,
        &[],
        &[],
        &contract.premises,
        statement,
        &mut Budget::default(),
    )
    .map_err(|e| format!("cannot form the independent receiver goal: {e:?}").into())
}
// Only the small, independently constructed wrong goal is copied. If it
// references a declaration, the caller has verified its signature prefix.
fn import_type(src: &TermArena, id: TermHandle, dst: &mut TermArena) -> TermHandle {
    let node = src.get(id);
    let children = node
        .children()
        .map(|id| import_type(src, id, dst))
        .collect::<Vec<_>>();
    dst.insert(node.rebuilt(&children))
}
fn replay(id: &str, path: &Path) -> Result<()> {
    let port = Port::parse(id)?;
    let artifact = CanonicalTerminalArtifact::from_bytes(&std::fs::read(path)?)?;
    let module = artifact.semantic_module();
    if module.proofs.theorem_citations.is_empty() {
        return Err("the saved program carries no named theorem citation".into());
    }
    validate_theorem_evidence(module, &mut Budget::default())?;
    let expectation = port.contract()?;
    for citation in &module.proofs.theorem_citations {
        replay_citation(module, citation, port, &expectation)?;
    }
    println!(
        "{}: saved proof accepted with {}; same proof refused for {} (type mismatch)",
        id,
        match port {
            Port::IntegerTransitivity { order, ty } => format!(
                "{} matched integer-theory assumptions",
                integer_theory::assumption_count(ty, order)
            ),
            Port::WordAndComm(_) | Port::WordOrComm(_) | Port::WordXorSelf(_) =>
                String::from("independently checked word-decision assumptions"),
            _ => String::from("no axioms"),
        },
        port.negative()
    );
    Ok(())
}

fn replay_citation(
    module: &terminal_psi::TerminalModule,
    citation: &terminal_psi::TheoremCitation,
    port: Port,
    expectation: &Contract,
) -> Result<()> {
    let terminal_psi::TheoremSource::Named(source_id) = citation.source else {
        return Err("expected a named theorem".into());
    };
    let scope = theorem_citation_context(module, citation)?;
    let contract = &scope.parameter.contract;
    let parameters: Vec<_> = contract
        .parameters
        .iter()
        .map(|p| (p.id, p.scalar_type))
        .collect();
    let required = &expectation.goal;
    if parameters != expectation.subjects
        || contract.requires != expectation.premises
        || !contract.data_subjects.is_empty()
        || !contract.proof_parameters.is_empty()
        || contract.ensures.as_slice() != std::slice::from_ref(required)
        || !port.retains_claim(
            &expectation.subjects,
            &contract.requires,
            &contract.ensures[0],
        )
    {
        return Err(format!("unexpected theorem contract: {contract:?}").into());
    }
    let named = module.machine(source_id).ok_or("missing cited machine")?;
    let [clause] = named.ensures.as_slice() else {
        return Err("the cited theorem must supply exactly one guarantee".into());
    };
    if &clause.proposition != required
        || named.requires != expectation.premises
        || named.parameters != contract.parameters
    {
        return Err("the cited source theorem has different inputs, premises or conclusion".into());
    }
    let Some(ProofTerm::Mathematical {
        certificate: bytes, ..
    }) = scope.actuals.get(citation.proof_position as usize)
    else {
        return Err("the named theorem has no saved proof term".into());
    };
    let mut proof = decode_mathematical_certificate(bytes)?;
    if !proof.certificate.context.is_empty() || proof.certificate.level_arity != 0 {
        return Err("the saved theorem has unexpected free hypotheses or level parameters".into());
    }
    match port {
        Port::WordAndComm(_) | Port::WordOrComm(_) | Port::WordXorSelf(_) => {
            let node = proof_admission::ProofNode {
                conclusion: required.clone(),
                rule: proof_admission::ProofRule::Primitive(
                    proof_admission::PrimitiveJudgment::ClosedIntegerRelation,
                ),
            };
            let mut independently_checked = proof_admission::verify_bounded_theorem(
                &expectation.subjects,
                &[],
                &[],
                required,
                &[],
                &[],
                &node,
                &mut Budget::default(),
            )
            .map_err(|e| format!("{e:?}"))?
            .denotation;
            if integer_theory::signature_bytes(&mut proof.arena, &proof.certificate.signature)?
                != integer_theory::signature_bytes(
                    &mut independently_checked.arena,
                    &independently_checked.certificate.signature,
                )?
                || certificate_assumption_closure(&proof.arena, &proof.certificate)
                    != certificate_assumption_closure(
                        &independently_checked.arena,
                        &independently_checked.certificate,
                    )
            {
                return Err("saved proof imports an unverified decision".into());
            }
        }
        Port::IntegerTransitivity { order, ty } => {
            integer_theory::verify_order_signature(&mut proof, expectation, ty, order)?
        }
        _ if !certificate_assumption_closure(&proof.arena, &proof.certificate).is_empty() => {
            return Err("the saved theorem has unexpected axioms".into());
        }
        _ => {}
    }
    let expected = expected_type(expectation, required)?;
    let receiver_key = theorem_implication_key(
        &expected.arena,
        &MathematicalCertificate::with_signature(
            expected.signature,
            vec![],
            expected.ty,
            expected.ty,
        ),
    )?;
    if receiver_key != theorem_implication_key(&proof.arena, &proof.certificate)? {
        return Err("the saved proof has a different complete mathematical type".into());
    }
    verify_mathematical_certificate(&mut proof.arena, &proof.certificate, &mut Budget::default())
        .map_err(|e| format!("saved theorem failed kernel checking: {e:?}"))?;

    let mut changed = expected_type(expectation, &expectation.false_goal)?;
    let changed_prefix = proof
        .certificate
        .signature
        .get(..changed.signature.len())
        .ok_or("the saved proof lacks the declarations of the independent false goal")?;
    if !changed_prefix.is_empty()
        && integer_theory::signature_bytes(&mut changed.arena, &changed.signature)?
            != integer_theory::signature_bytes(&mut proof.arena, changed_prefix)?
    {
        return Err("the independent false goal uses a different signature prefix".into());
    }
    proof.certificate.expected = import_type(&changed.arena, changed.ty, &mut proof.arena);
    match verify_mathematical_certificate(
        &mut proof.arena,
        &proof.certificate,
        &mut Budget::default(),
    ) {
        Err(CoreError::TypeMismatch { .. }) => Ok(()),
        other => Err(format!("unexpected kernel verdict on the changed goal: {other:?}").into()),
    }
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let (port, path) = match args.as_slice() {
        [path] => ("Bool.and_comm", path),
        [id, path] => (id.to_str().ok_or("theorem ID must be UTF-8")?, path),
        _ => return Err("usage: omega-proof-receiver [theorem-id] <saved.psi>".into()),
    };
    replay(port, Path::new(path))
}
