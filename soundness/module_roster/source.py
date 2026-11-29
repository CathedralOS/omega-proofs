"""Translate the receiver's operand selection and audit its helper handoffs."""

import re


def compact(text):
    return re.sub(r"\s+", "", text)


def ordered(text, pieces):
    rest = compact(text)
    for piece in pieces:
        needle = compact(piece)
        if needle not in rest:
            raise ValueError(f"review receiver correspondence at {piece}")
        rest = rest.split(needle, 1)[1]


def project(source, frame):
    body = source.split("pub fn verify_module_mathematical_actuals(", 1)[1].split(
        "pub(crate) mod indexed_theorem_roots", 1
    )[0]
    ordered(
        body,
        [
            "let actual_slots = slots::collect(module)?;",
            "let expected_slots = slots::collect(expected)?;",
            "slots::bind_rosters(module, expected)?;",
            "if actual_slots.len() != expected_slots.len()",
            "for actual in &actual_slots",
            ".filter(|(_, slot)| slot.key == actual.key)",
            "let (ordinal, trusted) = candidates.next().ok_or(Error::SourceCarrierMismatch)?;",
            "if candidates.next().is_some() || !matched.insert(ordinal)",
            "slots::bind_slot(module, actual, expected, trusted)?;",
            "if actual.actuals.len() != trusted.formals.len() || trusted.actuals.len() != trusted.formals.len()",
            "for ((term, formal), source_term) in actual.actuals.iter().zip(trusted.formals).zip(trusted.actuals)",
            "let carrier = expected.types.mathematical_carriers.iter().find(|row| row.type_identity == formal.type_identity);",
            "match (term, carrier)",
            "(ProofTerm::Mathematical { .. }, Some(carrier))",
            "let identity = expected.identities.text(formal.type_identity).ok_or(Error::SourceCarrierMismatch)?;",
            "let actual_carrier = module.types.mathematical_carriers.iter().find(|row| module.identities.text(row.type_identity) == Some(identity)).ok_or(Error::KernelCarrierMismatch)?;",
            "if actual_carrier.carrier_key != carrier.carrier_key",
            "let grant_carrier = if matches!(formal.source,terminal_psi::ProofFormalSource::GenericParameter(_))",
            "source_carrier = theorem_grant_carrier(source_term, identity, carrier)?;",
            "&source_carrier } else { carrier };",
            "prepare_mathematical_proof_actual(term,identity,&grant_carrier.carrier_key,)?;",
            "pending.push((decoded, grants(grant_carrier)?));",
            "(ProofTerm::MathematicalApplication {type_identity,certificate,arguments,formal_scope,},Some(carrier),)",
            "let identity = expected.identities.text(formal.type_identity).ok_or(Error::SourceCarrierMismatch)?;",
            "if type_identity != identity",
            "if actual_carrier.carrier_key != carrier.carrier_key",
            "let (caller, trusted_caller) = match formal_scope",
            "ProofFormalScope::Block => (&actual.block.erased_proof_formals,&trusted.block.erased_proof_formals,)",
            "ProofFormalScope::Invocation => (&actual.owner.contract.erased_proof_formals,&trusted.owner.contract.erased_proof_formals,)",
            "let ProofTerm::MathematicalApplication {arguments: source_arguments,formal_scope: source_scope,..} = source_term",
            "if arguments != source_arguments || formal_scope != source_scope",
            "applications::prepare(module,caller,expected,trusted_caller,certificate,arguments,&carrier.carrier_key,actual,trusted,budget,)?;",
            "pending.push((decoded, grants(carrier)?));",
            "(ProofTerm::Formal { .. } | ProofTerm::InvocationFormal { .. }, Some(carrier))",
            "forwarded_proof_formal(formal,term,source_term,&actual.owner.contract.erased_proof_formals,&actual.block.erased_proof_formals,)?;",
            "if module.identities.text(source.type_identity) != expected.identities.text(formal.type_identity)",
            "let _authorized = grants(carrier)?;",
            "(_, Some(_)) => return Err(Error::NotMathematical)",
            "(_, None) if slots::contains_mathematical(module,term,&actual.block.erased_proof_formals,&actual.owner.contract.erased_proof_formals,)",
            "return Err(Error::KernelCarrierMismatch);",
            "_ => {}",
            ".map(|(decoded, _)| (&decoded.arena, &decoded.certificate))",
            "verify_mathematical_certificates(&judgments, budget).map_err(Error::KernelBatch)?;",
            "for (decoded, granted) in &pending",
            "check_grants(decoded, granted)?;",
            "Ok(())",
        ],
    )
    helper = source.split("fn theorem_grant_carrier(", 1)[1].split(
        "pub fn verify_module_mathematical_actuals(", 1
    )[0]
    ordered(
        helper,
        [
            "let ProofTerm::Mathematical {type_identity,certificate,} = source",
            "if type_identity != identity",
            "decode_mathematical_certificate(certificate)",
            "theorem_implication_key(&trusted.arena, &trusted.certificate).map_err(Error::Wire)? != expected.carrier_key",
            "type_identity: expected.type_identity",
            "mathematical_carrier_key(&trusted.arena, &trusted.certificate)",
            "ProofTerm::InvocationFormal { position } => (invocation_formals, *position)",
            "ProofTerm::Formal { position } => (block_formals, *position)",
            "let source = formals.get(position as usize).ok_or(Error::SourceCarrierMismatch)?;",
            "if matches!(destination.source, GenericParameter(_)) && (!matches!(received, ProofTerm::InvocationFormal { .. }) || received != trusted || !matches!(source.source, GenericParameter(_)))",
            "Ok(source)",
        ],
    )
    app = source.split("pub(crate) mod applications", 1)[1].split(
        "pub(crate) mod slots", 1
    )[0]
    ordered(
        app,
        [
            "if arguments.is_empty()",
            "decode_mathematical_certificate(certificate)",
            "if decoded.certificate.level_arity != 0 || !decoded.certificate.context.is_empty()",
            "let signature = Signature::from_declarations(decoded.certificate.signature.clone());",
            "let mut result = decoded.certificate.expected;",
            "for argument in arguments",
            "let carrier = match argument",
            "MathematicalArgument::Formal { position }",
            "let source = caller.get(*position as usize)",
            "let trusted = trusted_caller.get(*position as usize)",
            "if module.identities.text(source.type_identity) != Some(identity)",
            "if actual_carrier.carrier_key != carrier.carrier_key",
            "MathematicalArgument::Scalar {type_identity,term,}",
            "let ScalarTerm::Value { id, scalar_type } = term",
            "for scope in [slot, trusted_slot]",
            "for value in scope.owner.parameters.iter().chain(&scope.block.parameters)",
            "if value.id == *id",
            "if value.scalar_type != *scalar_type",
            "if !found",
            "if actual_carrier.carrier_key != carrier.carrier_key",
            "weak_head_normalize(&mut decoded.arena, &signature, result, budget)",
            "let Term::Pi { domain, codomain } = decoded.arena.get(function)",
            "infer_sort(&mut decoded.arena,&Context::empty().with_signature(signature.clone()),domain,budget,)",
            "term: domain,expected: domain,..decoded.certificate.clone()",
            "if key != carrier.carrier_key",
            "result = codomain;",
            "infer_sort(&mut decoded.arena,&Context::empty().with_signature(signature.clone()),result,budget,)",
            "term: result,expected: result,..decoded.certificate.clone()",
            "if key != expected_result_key",
            "Ok(decoded)",
        ],
    )
    # Use the zipped field names themselves to select the three operands in the model.
    zipped = re.search(
        r"in(\w+)\.(\w+)\.iter\(\)\.zip\((\w+)\.(\w+)\)\.zip\((\w+)\.(\w+)\)",
        compact(body),
    )
    if zipped is None:
        raise ValueError("missing positional zip")
    names = {"actual": "c", "trusted": "t"}
    for symbol, owner, field in zip(
        ["TERM", "FORMAL", "SOURCE"],
        zipped.groups()[::2],
        zipped.groups()[1::2],
        strict=True,
    ):
        frame = frame.replace(
            "@@" + symbol + "@@", names[owner] + "." + field + "[s.pos]"
        )
    return frame
