use std::error::Error;
use std::path::Path;

use mathematical_kernel::{
    Budget, CoreError, MathematicalCertificate, Term, TermArena, TermHandle,
    certificate_assumption_closure, verify_mathematical_certificate,
};
use proof_admission::{BoundedImplicationType, denote_bounded_implication_type};
use semantic_vocabulary::{ProofTerm, Proposition, ScalarTerm, ScalarType, ValueId};
use terminal_codec::{
    CanonicalTerminalArtifact, decode_mathematical_certificate, theorem_citation_context,
    theorem_implication_key, validate_theorem_evidence,
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn subjects() -> [(ValueId, ScalarType); 2] {
    [1, 2].map(|i| (ValueId::new(i).unwrap(), ScalarType::Boolean))
}

// Psi orders conjunction operands and merges identical clauses. Building the
// two source expressions independently gives the same canonical conjunction
// when both sides use AND. Its reflexive implication retains both variables.
fn statement(wrong_goal: bool) -> Result<Proposition> {
    use terminal_codec::contract_forms::{RepeatedClauses, clauses, conjunction, equal};
    let [x, y] =
        subjects().map(|(id, ty)| equal(ScalarTerm::value(id, ty), ScalarTerm::Boolean(true)));
    let (x, y) = (x?, y?);
    let left = conjunction(vec![x.clone(), y.clone()])?;
    let swapped = vec![y, x];
    let right = if wrong_goal {
        Proposition::Disjunction(clauses(swapped, RepeatedClauses::Merge)?)
    } else {
        conjunction(swapped)?
    };
    let implies = |lhs, rhs| Proposition::Implication {
        premise: Box::new(lhs),
        conclusion: Box::new(rhs),
    };
    if left == right {
        return Ok(implies(left, right));
    }
    let both_true = conjunction(vec![left.clone(), right.clone()])?;
    let both_false = conjunction(vec![
        implies(left, Proposition::Falsehood),
        implies(right, Proposition::Falsehood),
    ])?;
    Ok(Proposition::Disjunction(clauses(
        vec![both_true, both_false],
        RepeatedClauses::Merge,
    )?))
}
fn expected_type(statement: &Proposition) -> Result<BoundedImplicationType> {
    denote_bounded_implication_type(
        &subjects(),
        &[],
        &[],
        &[],
        statement,
        &mut Budget::default(),
    )
    .map_err(|e| format!("cannot form the independent receiver goal: {e:?}").into())
}

// Check the meaning of the saved premise without the canonicalization helpers
// used to construct our expected certificate type.
fn retains_both_inputs(statement: &Proposition) -> bool {
    let Proposition::Implication {
        premise,
        conclusion,
    } = statement
    else {
        return false;
    };
    let Proposition::Conjunction(parts) = premise.as_ref() else {
        return false;
    };
    let positive = |clause: &Proposition, id, ty| {
        let Proposition::Equal(a, b) = clause else {
            return false;
        };
        let value = ScalarTerm::value(id, ty);
        let yes = ScalarTerm::Boolean(true);
        (a == &value && b == &yes) || (a == &yes && b == &value)
    };
    premise == conclusion
        && parts.len() == 2
        && subjects()
            .into_iter()
            .all(|(id, ty)| parts.iter().any(|clause| positive(clause, id, ty)))
}

// The input here is a small, locally constructed, closed type. In particular
// its constants must not refer to declarations in the sender's signature.
fn import_closed_type(src: &TermArena, id: TermHandle, dst: &mut TermArena) -> Result<TermHandle> {
    let node = src.get(id);
    if matches!(node, Term::Constant { .. }) {
        return Err("the receiver's Bool theorem unexpectedly depends on a declaration".into());
    }
    let children = node
        .children()
        .map(|id| import_closed_type(src, id, dst))
        .collect::<Result<Vec<_>>>()?;
    Ok(dst.insert(node.rebuilt(&children)))
}

fn replay(path: &Path) -> Result<()> {
    let artifact = CanonicalTerminalArtifact::from_bytes(&std::fs::read(path)?)?;
    let module = artifact.semantic_module();
    if module.proofs.theorem_citations.is_empty() {
        return Err("the saved program carries no named theorem citation".into());
    }
    validate_theorem_evidence(module, &mut Budget::default())?;
    for citation in &module.proofs.theorem_citations {
        replay_citation(module, citation)?;
    }
    println!(
        "Bool.and_comm: saved proof accepted with no axioms; same proof refused for the OR goal (type mismatch)"
    );
    Ok(())
}

fn replay_citation(
    module: &terminal_psi::TerminalModule,
    citation: &terminal_psi::TheoremCitation,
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
    let required = statement(false)?;
    if parameters != subjects()
        || !contract.requires.is_empty()
        || !contract.data_subjects.is_empty()
        || !contract.proof_parameters.is_empty()
        || contract.ensures.as_slice() != std::slice::from_ref(&required)
        || !retains_both_inputs(&contract.ensures[0])
    {
        return Err(format!("unexpected theorem contract: {contract:?}").into());
    }
    let named = module.machine(source_id).ok_or("missing cited machine")?;
    let [clause] = named.ensures.as_slice() else {
        return Err("the cited theorem must supply exactly one guarantee".into());
    };
    if clause.proposition != required
        || !named.requires.is_empty()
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
    if !proof.certificate.context.is_empty()
        || proof.certificate.level_arity != 0
        || !certificate_assumption_closure(&proof.arena, &proof.certificate).is_empty()
    {
        return Err("the saved theorem has unexpected free hypotheses or axioms".into());
    }
    let expected = expected_type(&required)?;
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

    let changed = expected_type(&statement(true)?)?;
    if !changed.signature.is_empty() {
        return Err("the independent false goal has unexpected declarations".into());
    }
    proof.certificate.expected = import_closed_type(&changed.arena, changed.ty, &mut proof.arena)?;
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
    let [path]: [_; 1] = std::env::args_os()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "usage: omega-proof-receiver <saved.psi>")?;
    replay(Path::new(&path))
}
