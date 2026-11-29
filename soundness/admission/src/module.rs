use mathematical_kernel::Budget;
use semantic_vocabulary::ProofTerm;
use std::{collections::BTreeSet, error::Error, path::Path};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_wire::{
    MathematicalProofActualError, decode_mathematical_certificate, mathematical_carrier_key,
    theorem_citation_context, verify_module_mathematical_actuals,
};

// Recompile the same fixed source separately for the expected module and the
// received module. The receiving policy chooses grants using only the former.
pub fn check(
    received_path: &Path,
    trusted_path: &Path,
    integer: bool,
) -> Result<(), Box<dyn Error>> {
    let received = CanonicalTerminalArtifact::from_bytes(&std::fs::read(received_path)?)?;
    let trusted = CanonicalTerminalArtifact::from_bytes(&std::fs::read(trusted_path)?)?;
    let (received, trusted) = (received.semantic_module(), trusted.semantic_module());
    let citation = trusted
        .proofs
        .theorem_citations
        .first()
        .ok_or("missing named citation in trusted program")?;
    let context = theorem_citation_context(trusted, citation)?;
    let Some(ProofTerm::Mathematical { certificate, .. }) =
        context.actuals.get(citation.proof_position as usize)
    else {
        return Err("missing trusted mathematical proof".into());
    };
    let decoded = decode_mathematical_certificate(certificate)?;
    let grant_key = mathematical_carrier_key(&decoded.arena, &decoded.certificate)?;
    #[expect(
        clippy::result_large_err,
        reason = "the terminal-wire API fixes the grant callback error type"
    )]
    let run = |granted: BTreeSet<u32>| {
        let mut matched = 0;
        let result = verify_module_mathematical_actuals(
            received,
            trusted,
            |carrier| {
                if carrier.carrier_key == grant_key {
                    matched += 1;
                    Ok(granted.clone())
                } else {
                    Ok(BTreeSet::new())
                }
            },
            &mut Budget::default(),
        );
        (matched, result)
    };
    let required = if integer {
        BTreeSet::from([0, 1, 2, 3, 69])
    } else {
        BTreeSet::new()
    };
    let (count, result) = run(required.clone());
    result.map_err(|e| format!("batch receiver rejected the reference policy: {e:?}"))?;
    if count == 0 {
        return Err("no batch member requested the trusted full key".into());
    }
    if integer {
        let mut missing = required;
        missing.remove(&69);
        match run(missing).1 {
            Err(MathematicalProofActualError::UngrantedAssumptions(ordinals))
                if ordinals == BTreeSet::from([69]) => {}
            other => {
                return Err(format!(
                    "unexpected batch verdict without order transitivity: {other:?}"
                )
                .into());
            }
        }
    }
    println!("module authorized {count} proof slots; integer assumption control = {integer}");
    Ok(())
}
