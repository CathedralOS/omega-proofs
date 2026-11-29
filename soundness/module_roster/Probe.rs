use mathematical_kernel::Budget;
use semantic_vocabulary::{InvocationSite, ProofTerm};
use std::{collections::BTreeSet, error::Error, path::Path};
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{OperationKind, TerminalModule};
use terminal_wire::{MathematicalProofActualError, verify_module_mathematical_actuals};

fn arguments(module: &mut TerminalModule) -> Result<(&mut Vec<ProofTerm>, usize), Box<dyn Error>> {
    let citation = module
        .proofs
        .theorem_citations
        .first()
        .ok_or("missing theorem citation")?;
    let InvocationSite::Operation(site) = citation.site else {
        return Err("expected operation".into());
    };
    let index = citation.proof_position as usize;
    let owner = module
        .machines
        .iter_mut()
        .find(|owner| owner.id == citation.machine)
        .ok_or("missing owner")?;
    let op = owner
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.operations)
        .find(|op| op.id == site)
        .ok_or("missing operation")?;
    let (OperationKind::Call {
        erased_proof_arguments: args,
        ..
    }
    | OperationKind::CallUnit {
        erased_proof_arguments: args,
        ..
    }
    | OperationKind::CallStructuralScalar {
        erased_proof_arguments: args,
        ..
    }
    | OperationKind::CallStructuralWithScalarArguments {
        erased_proof_arguments: args,
        ..
    }) = &mut op.kind
    else {
        return Err("expected a call".into());
    };
    if !matches!(args.get(index), Some(ProofTerm::Mathematical { .. })) {
        return Err("expected concrete named evidence".into());
    }
    Ok((args, index))
}

fn read(path: &Path) -> Result<CanonicalTerminalArtifact, Box<dyn Error>> {
    Ok(CanonicalTerminalArtifact::from_bytes(&std::fs::read(
        path,
    )?)?)
}

fn main() -> Result<(), Box<dyn Error>> {
    let paths: Vec<_> = std::env::args_os().skip(1).collect();
    let [actual, expected] = paths.as_slice() else {
        return Err("supply a received and a trusted Psi".into());
    };
    let actual = read(Path::new(actual))?;
    let expected = read(Path::new(expected))?;
    for mode in [
        "baseline",
        "omit_received",
        "omit_trusted",
        "append_received",
        "wrong_concrete_type",
        "swap_two_slots",
        "wrong_forward_scope",
    ] {
        let mut received = actual.semantic_module().clone();
        let mut trusted = expected.semantic_module().clone();
        let (args, index) = arguments(if mode == "omit_trusted" {
            &mut trusted
        } else {
            &mut received
        })?;
        match mode {
            "omit_received" | "omit_trusted" => {
                args.remove(index);
            }
            "append_received" => args.push(args[index].clone()),
            "swap_two_slots" => {
                let [
                    ProofTerm::Mathematical {
                        type_identity: left,
                        ..
                    },
                    ProofTerm::Mathematical {
                        type_identity: right,
                        ..
                    },
                ] = args.as_slice()
                else {
                    return Err("fixture requires two concrete slots".into());
                };
                if left == right {
                    return Err("wrong-slot control requires different carrier types".into());
                }
                args.swap(0, 1);
            }
            "wrong_concrete_type" => {
                let ProofTerm::Mathematical { type_identity, .. } = &mut args[index] else {
                    unreachable!()
                };
                type_identity.push_str(".wrong");
            }
            "wrong_forward_scope" => args[index] = ProofTerm::Formal { position: 0 },
            _ => {}
        }
        let mut grant_count = 0;
        #[expect(
            clippy::result_large_err,
            reason = "the production receiver fixes its callback error type"
        )]
        let result = verify_module_mathematical_actuals(
            &received,
            &trusted,
            |_| {
                grant_count += 1;
                Ok(BTreeSet::new())
            },
            &mut Budget::default(),
        );
        match (mode, result) {
            ("baseline", Ok(())) if grant_count == 2 => {
                println!("{mode} accepted with {grant_count} callbacks")
            }
            (_, Err(MathematicalProofActualError::SourceCarrierMismatch)) if mode != "baseline" => {
                println!("{mode} refused SourceCarrierMismatch")
            }
            (_, verdict) => {
                return Err(format!(
                    "unexpected verdict for {mode}: {verdict:?} ({grant_count} callbacks)"
                )
                .into());
            }
        }
    }
    Ok(())
}
