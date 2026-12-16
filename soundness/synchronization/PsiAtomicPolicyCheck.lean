import PsiAtomicPolicy

open Omega.Synchronization.Compiler.AtomicPolicy

-- A narrow source review of the two order matrices, after decoding.
-- Require unique table starts and reject unrecognized alternatives.
private def between (s left right : String) : Option String := do
  let [_, rest] := s.splitOn left | none
  let value :: _ :: _ := rest.splitOn right | none
  return value

private def names := ["NoOrdering", "Receive", "Publish", "ReceivePublish", "GlobalOrder"]

private def rust (s wire : String) : Option Matrix := do
  let mapping ← between wire "Ordering: MemoryOrdering, \"MemoryOrdering\" {\n        " "\n    }"
  let codes := names.zipIdx 1
  guard (mapping == String.intercalate ", " (codes.map fun (key,i) => s!"{i} => {key}") ++ ",")
  let parse := fun (part : String) => (part.splitOn " | ").mapM fun token => do
    let some (_,n) := codes.find? (fun (key,_) => token == "Self::" ++ key) | none
    return n
  let simple := fun (op : String) => do
    let body ← between s ("pub const fn valid_for_" ++ op ++
      "(self) -> bool {\n        matches!(self, ") ")\n    }"
    parse body
  let cmp ← between s ("pub const fn valid_compare_exchange_failure(self, success: Self) -> bool {\n" ++
    "        match success {\n") "\n        }\n    }"
  let arms := (cmp.replace "{\n                matches!" "matches!").replace ")\n            }" "),"
  let lines := arms.splitOn "\n"
  guard (lines.length == names.length)
  let failures ← (names.zip lines).mapM fun (key, line) => do
    let head := "            Self::" ++ key ++ " => matches!(self, "
    guard (line.startsWith head && line.endsWith "),")
    parse (((line.drop head.length).dropEnd 2).toString)
  return (← simple "load") :: (← simple "store") :: failures

private def omega (s : String) : Option Matrix := do
  let parse := fun (field part : String) => (part.splitOn " || ").mapM fun token => do
    let head := field ++ " == "
    let some n := ((token.drop head.length).dropEnd 2).toString.toNat? | none
    guard (token == head ++ toString n ++ "u8")
    return n
  let cmp ← between s
    "machine sync_cmpxchg_orderings_legal(\n    success: u8,\n    failure: u8\n) -> bool {\n    match success {\n"
    "\n        _ -> false\n    }\n}"
  let lines := cmp.splitOn "\n"
  guard (lines.length == names.length)
  let failures ← (lines.zipIdx 1).mapM fun (line, i) => do
    let head := "        " ++ toString i ++ "u8 -> "
    guard (line.startsWith head && line.endsWith ",")
    parse "failure" ((line.drop head.length).dropEnd 1).toString
  let body ← between s "machine sync_atomic_access_tag(" "\nmachine sync_observe_operation("
  let [_,load,store] := body.splitOn "match ord.status == |codec|::CODEC_OK && (" | none
  let simple := fun (arm : String) (tag : Nat) => do
    let test :: _ :: _ := arm.splitOn (") {\n                                        true -> " ++
      toString tag ++ "u8,\n                                        false -> 255u8\n") | none
    parse "ord.value" test
  let check := "match fail.status == |codec|::CODEC_OK && sync_cmpxchg_orderings_legal(succ.value, fail.value) {\n" ++
    "                                        true -> 74u8,\n                                        false -> 255u8\n"
  guard ((body.splitOn check).length == 3)
  guard (body.contains "3u8 -> 75u8,\n                                4u8 -> 73u8,")
  return (← simple load 71) :: (← simple store 72) :: failures

private def flat (text : String) : String :=
  String.intercalate " " (((text.splitOn "\n").map fun l => l.trimAscii.toString).filter (· != ""))

private def containsOnce (text : String) (parts : List String) : Bool :=
  let src := flat text
  parts.all fun p => (src.splitOn (flat p)).length == 2

-- Review the separation between producing a portable module, checking
-- native inputs and executing Psi. A hardware approval is never a
-- runtime grant. The CLI manifest also binds the complete source files.
private def cliGates (walker irq execution : String) : Bool :=
  containsOnce walker [
    "let reentrant = !decl.published_synchronous_entries.is_empty();",
    "let Some(callable) = &decl.declaration else { return !reentrant; };",
    "StaticInterruptInstall => interrupts, _ if reentrant => false, OwnedActivation(_) => false,",
    "| StaticInterruptArrivalFrame => interrupts,",
    "SynchronizationRow::ProcessExit(_) => true, SynchronizationRow::Other(_) => false,",
    "reviewed(row) || matches!(row, SynchronizationRow::Other(141 | 142))",
    "if boundary.published_synchronous_entries.is_empty() { return false; }",
    "if interrupts && module .interfaces .installed_interrupt_registrations .iter() .any(|r| {
      r.registrar_boundary == id && selected_checked_provider_body(module, boundary) == Some(r.machine)
      && module .boundary_machine(r.installer) .is_some_and(|installer| {
      installer.published_synchronous_entries == boundary.published_synchronous_entries }) })",
    "if admission == Admission::Native { return selected_checked_provider_body(module, requirement).is_some(); }",
    "for candidate in &module.interfaces.provider_candidates {
      if candidate.boundary == requirement.id { if module.machine(candidate.candidate).is_none() {
      return false; } found = true; } }",
    "found && matches!( requirement .declaration .as_ref() .map(|callable| &callable.execution),
      Some(terminal_psi::CheckedBoundaryExecution::Provider) )",
    "local(boundary) && boundary .published_synchronous_entries .iter() .all(|&service| {",
    "module.service(service).is_some() && requirements.peek().is_some()
      && requirements .all(|leaf| leaf.published_synchronous_entries.is_empty() && local(leaf))",
    "let interrupts = interrupts::reviewed(module);
      first_unreviewed_with( module, root, reviewed_for_publication,
      |id| local_provider_choice(module, id, admission, interrupts), interrupts, )",
    "let accepted = match row {
      SynchronizationRow::ProcessExit(id) => reviewed_boundary(module, id, false),
      SynchronizationRow::BoundaryCall(id) => { reviewed_boundary(module, id, interrupts)
      || pending_provider(id) || (module.activation_operation(id).is_some() && *caller) }
      SynchronizationRow::Other(152 | 153) if interrupts => true, _ => admit_row(row), };
      if !accepted { rejected = Some((machine.map_or(0, |body| body.id.get()), row.tag())); }",
    "pub fn first_unreviewed_row( module: &TerminalModule, root: Option<TargetMachineCallable>,
      ) -> Option<(u64, u8)> { first_unreviewed_with(module, root, reviewed, |_| false, false) }",
    "first_unreviewed_hardware_row(module, root, Admission::Native)",
    "let root = module.entry.or_else(|| { module .machines .first()
      .map(|body| TargetMachineCallable::Machine(body.id)) });
      if let Some((machine, tag)) = first_unreviewed_hardware_row(module, root, Admission::Publication)
      { return Err(format!("] &&
  containsOnce irq [
    "if registrations.is_empty() || terminal_wire::sealing::validate_installed_interrupts(module).is_err()
       || !helpers_match(module) { return false; }",
    "decl == &cb.body && bodies.get(i + 1).is_none_or(|&(next, _)| next != decl)",
    "terminal_psi::commit_published_write_frame(helper.published_contract, frame.as_deref())
       != helper.body.contract { return false; }",
    "if local(cb).is_none() || cb.static_machine_ordinal as usize != ordinal
       || !entries.next().is_some_and(|arg| selected(arg, cb))
       || module.identities.text(inbound.identity) != Some(cb.requirement.as_str())",
    "if entries.next().is_some() { return false; }"] &&
  containsOnce execution [
    "self.check_synchronization_rows_with( entry, crate::float_result_policy::FloatEvaluation::Runtime, )",
    "let root = Some(terminal_psi::TargetMachineCallable::Machine(entry));
      let unreviewed = match float_evaluation {
      crate::float_result_policy::FloatEvaluation::CompileTime => {
        if self .closed_module() .is_ok_and(|closed| closed.admits_package_policy(entry)) { None } else {
        terminal_codec::first_unreviewed_publication_row(self.module(), root) } }
      crate::float_result_policy::FloatEvaluation::Runtime => {
        terminal_codec::first_unreviewed_row(self.module(), root) } };
      if unreviewed.is_some() { return Err(TerminalInterpretError::UnsupportedSemanticVariant("]

private def originalPublication (walker : String) : Option Unit := do
    let [_, _] := walker.splitOn r#"fn reviewed_boundary(module: &TerminalModule, id: BoundaryMachineId) -> bool {
    use terminal_psi::CheckedBoundaryExecution::*;
    let Some(decl) = module.boundary_machine(id) else {
        return false;
    };
    if !decl.published_synchronous_entries.is_empty() {
        return false;
    }
    // A requirement without a checked callable cannot select a sealed operation.
    // Its actual supply still needs independent installation admission.
    let Some(callable) = &decl.declaration else {
        return true;
    };
    match callable.execution {
        OwnedActivation(_)
        | StaticInterruptInstall
        | StaticInterruptContext
        | StaticInterruptBeginCompletion
        | StaticInterruptFinishCompletion
        | StaticInterruptArrivalFrame => false,
        Provider
        | NumericPrimitive
        | LayoutTargetFacts
        | HostedPrimitive { .. }
        | AccessInitialize
        | AccessMoveOut
        | AccessRelocate
        | AccessView
        | EmptyRunRelease
        | RunPartition(_)
        | RunSlice(_)
        | ByteRun(_)
        | ZeroedRun { .. } => true,
    }
}

fn reviewed(row: SynchronizationRow) -> bool {
    match row {
        SynchronizationRow::Other(0) => true,
        SynchronizationRow::MayBlock => true,
        SynchronizationRow::CallerTransfer => true,
        SynchronizationRow::Atomic(_) => true,
        SynchronizationRow::CatalogCall => true,
        SynchronizationRow::BoundaryCall(_) => true,
        SynchronizationRow::ProcessExit(_) => true,
        SynchronizationRow::Other(_) => false,
    }
}

fn reviewed_for_publication(row: SynchronizationRow) -> bool {
    reviewed(row) || matches!(row, SynchronizationRow::Other(141 | 142))
}

/// An uninstalled artifact can carry a provider choice whose declared
/// synchronous entries resolve to local leaf providers. The full scan
/// inspects every candidate body. This evidence never selects a provider
/// or authorizes an installed call.
fn local_provider_choice(module: &TerminalModule, id: BoundaryMachineId) -> bool {
    let Some(boundary) = module.boundary_machine(id) else {
        return false;
    };
    let local = |requirement: &terminal_psi::BoundaryMachineDeclaration| {
        let mut found = false;
        for candidate in &module.interfaces.provider_candidates {
            if candidate.boundary == requirement.id {
                if module.machine(candidate.candidate).is_none() {
                    return false;
                }
                found = true;
            }
        }
        found
            && matches!(
                requirement
                    .declaration
                    .as_ref()
                    .map(|callable| &callable.execution),
                Some(terminal_psi::CheckedBoundaryExecution::Provider)
            )
    };
    !boundary.published_synchronous_entries.is_empty()
        && local(boundary)
        && boundary
            .published_synchronous_entries
            .iter()
            .all(|&service| {
                let mut requirements = module
                    .interfaces
                    .boundary_machines
                    .iter()
                    .filter(|requirement| requirement.owning_service == Some(service))
                    .peekable();
                module.service(service).is_some()
                    && requirements.peek().is_some()
                    && requirements
                        .all(|leaf| leaf.published_synchronous_entries.is_empty() && local(leaf))
            })
}

fn first_unreviewed_with(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    admit_row: impl Fn(SynchronizationRow) -> bool,
    pending_provider: impl Fn(BoundaryMachineId) -> bool,
) -> Option<(u64, u8)> {
    let caller = std::cell::LazyCell::new(
        || matches!(root, Some(TargetMachineCallable::Machine(id)) if module.caller_owned_transfers(id)),
    );
    let mut rejected = None;
    visit_at(module, root, |machine, row| {
        if rejected.is_some() {
            return;
        }
        let accepted = match row {
            SynchronizationRow::BoundaryCall(id) | SynchronizationRow::ProcessExit(id) => {
                reviewed_boundary(module, id)
                    || (matches!(row, SynchronizationRow::BoundaryCall(_))
                        && (pending_provider(id)
                            || (module.activation_operation(id).is_some() && *caller)))
            }
            _ => admit_row(row),
        };
        if !accepted {
            rejected = Some((machine.map_or(0, |body| body.id.get()), row.tag()));
        }
    });
    rejected
}

/// Check every body before Psi execution. The caller selects the actual root.
/// Typed boundary calls and completion sites still require separate
/// installation and provider checks.
pub fn first_unreviewed_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> Option<(u64, u8)> {
    first_unreviewed_with(module, root, reviewed, |_| false)
}

/// Check every body before Psi publication or native lowering. Checked hardware
/// assembly (`141`, `142`) is verified against the target architecture in
/// native Stage 01, while the Psi interpreter still refuses it via
/// [`first_unreviewed_row`].
pub fn first_unreviewed_publication_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> Option<(u64, u8)> {
    first_unreviewed_with(module, root, reviewed_for_publication, |_| false)
}

/// Reject unsupported executable content before writing any Psi bytes.
/// Cohorts and components may have no default entry. A representative
/// machine checks membership only. All bodies are scanned, and the host
/// must independently admit the actual root and its provider installation.
pub fn admit_psi_publication(module: &TerminalModule) -> Result<(), String> {
    let root = module.entry.or_else(|| {
        module
            .machines
            .first()
            .map(|body| TargetMachineCallable::Machine(body.id))
    });
    if let Some((machine, tag)) =
        first_unreviewed_with(module, root, reviewed_for_publication, |id| {
            local_provider_choice(module, id)
        })
    {
        return Err(format!(
            "Psi synchronization admission refused machine {machine}, tag {tag}"
        ));
    }
    Ok(())
}"# | none
    return ()

-- These narrow source checks detect changes to the connection between
-- illegal orderings, ordinary refusal and private guest loan construction.
private def guards (mandatory hosted typed : Bool) (walker access loans : String) : Option Unit := do
  if mandatory then
    if !hosted then originalPublication walker
    -- Direct-call transfer coverage is separate from the caller-owned
    -- activation path. Guard the classifier and every use of its result.
    let expected := (r#"fn direct_caller_transfers(module: &TerminalModule) -> bool {
    use terminal_psi::TerminalSuspensionCallTarget;
    let execution = &module.execution;
    let plans = &execution.suspension_call_plans;
    let sites = &execution.suspension_call_sites;
    if plans.is_empty()
        || plans.len() != execution.suspension_call_plan_count as usize
        || plans.len() != sites.len()
        || !execution.task_activation_demands.is_empty()
        || !execution.callables.descriptors.is_empty()
        || !module.interfaces.provider_candidates.is_empty()
        || !module.interfaces.callback_applications.is_empty()
        || !module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
    {
        return false;
    }
    let mut covered = vec![false; plans.len()];
    for machine in &module.machines {
        if machine.declared_must_suspend
            || machine.declared_must_block
            || machine
                .blocks
                .iter()
                .any(|block| matches!(block.terminator, Terminator::ExternalCompletion { .. }))
        {
            return false;
        }
        for instruction in machine.operations() {
            if !matches!(
                operation(&instruction.kind),
                SynchronizationRow::Other(0) | SynchronizationRow::Atomic(_)
            ) {
                return false;
            }
            let Some(callee) = instruction.kind.direct_callee() else {
                if instruction.suspension_crossing.is_some() {
                    return false;
                }
                continue;
            };
            let Some(target) = module.machine(callee) else {
                return false;
            };
            let Some(crossing) = instruction.suspension_crossing else {
                if target.published_may_suspend {
                    return false;
                }
                continue;
            };
            let key = (instruction.id, crossing);
            let Ok(index) =
                plans.binary_search_by_key(&key, |plan| (plan.operation, plan.crossing))
            else {
                return false;
            };
            let site = &sites[index];
            if !machine.published_may_suspend
                || !target.published_may_suspend
                || covered[index]
                || (site.operation, site.crossing) != key
                || site.target != TerminalSuspensionCallTarget::Machine(callee)
                || plans[index].target != site.target
            {
                return false;
            }
            covered[index] = true;
        }
    }
    covered.into_iter().all(|present| present)
}

/// A shared test image may have no default entry. Re-evaluate the entry
/// obligation at the installed root, preserving every other global and
/// body observation. This does not authorize the choice of entry.
pub fn visit_at(
    module: &TerminalModule,
    entry: Option<TargetMachineCallable>,
    mut record: impl FnMut(Option<&terminal_psi::TerminalMachine>, SynchronizationRow),
) {
    let mut emit = |row| record(None, row);
    use SynchronizationRow::*;
    let execution = &module.execution;
    let interfaces = &module.interfaces;
    match entry {
        Some(TargetMachineCallable::Boundary(_)) => emit(Other(38)),
        Some(TargetMachineCallable::Machine(id)) if module.machines.iter().any(|m| m.id == id) => {}
        _ => emit(Other(255)),
    }
    let caller = matches!(entry, Some(TargetMachineCallable::Machine(id)) if module.caller_owned_transfers(id));
    let transfer = caller || direct_caller_transfers(module);
    if !caller && !execution.task_activation_demands.is_empty() {
        emit(Other(122));
    }
    if !transfer
        && (execution.suspension_call_plan_count != 0
            || !execution.suspension_call_sites.is_empty()
            || !execution.suspension_call_plans.is_empty())
    {
        emit(Other(121));
    }
    if !interfaces.callback_applications.is_empty()"# ++ (if hosted then " || has_registrar(module)" else "") ++ r#" {
        emit(Other(152));
    }
    if !interfaces.installed_interrupt_registrations.is_empty() {
        emit(Other(153));
    }
    // Compute the catalog obligation once, and only for modules with
    // indirect calls. Every possible descriptor must select a local body.
    let local = std::cell::LazyCell::new(|| {
        let ids: std::collections::BTreeSet<_> = module.machines.iter().map(|m| m.id).collect();
        let descriptors = &execution.callables.descriptors;
        !descriptors.is_empty() && descriptors.iter().all(|d| ids.contains(&d.machine))
    });
    for machine in &module.machines {
        let mut emit = |row| record(Some(machine), row);
        if machine.blocks.is_empty() {
            emit(Other(255));
        }
        for block in &machine.blocks {
            for op in &block.operations {
                let row = operation(&op.kind);
                emit(if caller && matches!(row, Other(125 | 126)) {
                    CallerTransfer
                } else if row == CatalogCall && !*local {
                    Other(111)
                } else {
                    row
                });
                if op.suspension_crossing.is_some() {
                    emit(if transfer { CallerTransfer } else { Other(121) });
                }
            }
            emit(match block.terminator {
                Terminator::ExternalCompletion {
                    boundary,
                    kind: ExternalCompletionKind::ProcessExit,
                    ..
                } => ProcessExit(boundary),
                Terminator::PrivilegeExit { .. } => Other(142),
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. } => Other(0),
            });
            if block.assembly_exit.is_some() {
                emit(Other(142));
            }
        }
        if machine.published_may_suspend
            || machine.declared_must_block
            || machine.declared_must_suspend
        {
            emit(if transfer { CallerTransfer } else { Other(121) });
        } else if machine.published_may_block {
            emit(MayBlock);
        }
    }
}"#)
    let expected := if !typed then expected else
      expected.replace "plans.is_empty()\n        || plans.len()" "plans.len()"
        |>.replace "            if !matches!(\n                operation(&instruction.kind),\n                SynchronizationRow::Other(0)" r#"            // Claim operations use the current activation's provisioned
            // storage. Establishment can reject the extent immediately.
            // Custody, bounds and release order are checked independently.
            if !matches!(
                operation(&instruction.kind),
                SynchronizationRow::Other(0 | 125 | 126)"#
        |>.replace "    let transfer = caller || direct_caller_transfers(module);" r#"    // Ordinary modules without claims or suspension rows need no second walk.
    let transfer = std::cell::LazyCell::new(|| caller || direct_caller_transfers(module));"#
        |>.replace r#"if !transfer
        && (execution.suspension_call_plan_count != 0
            || !execution.suspension_call_sites.is_empty()
            || !execution.suspension_call_plans.is_empty())"# r#"if (execution.suspension_call_plan_count != 0
        || !execution.suspension_call_sites.is_empty()
        || !execution.suspension_call_plans.is_empty())
        && !*transfer"#
        |>.replace "caller && matches!(row, Other(125 | 126))" "matches!(row, Other(125 | 126)) && *transfer"
        |>.replace "                    emit(if transfer { CallerTransfer } else { Other(121) });" r#"                    emit(if *transfer {
                        CallerTransfer
                    } else {
                        Other(121)
                    });"#
        |>.replace "            emit(if transfer { CallerTransfer } else { Other(121) });" r#"            emit(if *transfer {
                CallerTransfer
            } else {
                Other(121)
            });"#
    let [_, _] := walker.splitOn expected | none
  else
    let [_, _] := walker.splitOn r#"pub fn first_disallowed_ordinary_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> Option<(u64, u8)> {
    let mut rejected = None;
    visit_at(module, root, |machine, row| {
        if matches!(row, SynchronizationRow::Other(170..=176 | 255)) && rejected.is_none() {
            rejected = Some((machine.map_or(0, |body| body.id.get()), row.tag()));
        }
    });
    rejected
}"# | none
  let [_, _] := walker.splitOn r#"        AtomicAccess { event, .. } if event.ordering_is_legal() => {
            return SynchronizationRow::Atomic(*event);
        }
        AtomicAccess { .. } => 255,
        AtomicFence { .. } => 76,"# | none
  let [_, _] := access.splitOn r#"        let guest_atomic = match backing {
            Some(ScalarCell::Local(_)) => true,
            Some(ScalarCell::Resident { backing, .. }) => {
                is_guest_atomic_backing(backing.as_ref(), scalar_type)
            }
            None => false,
        };
        if !guest_atomic {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "atomic access requires a local scalar cell",
            ));
        }"# | none
  let [_, _] := loans.splitOn r#"            if !home.is::<GuestScalarHome>()
                && !home
                    .downcast_ref::<ComponentScalarView>()
                    .is_some_and(|parent| parent.access.atomic == Some(atom))
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "component atomic loan requires the original guest cell",
                ));
            }
        }
        Ok(ScalarCell::Resident {
            scalar_type: *scalar_type,
            backing: Rc::new(ComponentScalarView {
                original: Rc::clone(backing),
                lifetime: Rc::downgrade(&self.0),
                access,
                scalar_type: *scalar_type,
            }),
        })
    }
}

pub(crate) fn is_guest_atomic_backing(
    backing: &dyn TerminalScalarBacking,
    scalar_type: ScalarType,
) -> bool {
    let home: &dyn std::any::Any = backing;
    home.is::<GuestScalarHome>()
        || home
            .downcast_ref::<ComponentScalarView>()
            .is_some_and(|view| {
                view.access
                    .atomic
                    .is_some_and(|atom| atom.scalar_type() == scalar_type)
            })
}"# | none
  return ()

def main (args : List String) : IO Unit := do
  let typed := args.head? == some "--typed-cli"
  let hosted := typed || args.head? == some "--hosted-cli"
  let mandatory := hosted || args.head? == some "--mandatory"
  if hosted then
    let [_,_,_,_,hostWalker,_,_,irq,execution] := args | throw (IO.userError "Missing CLI atomic order inputs")
    unless cliGates (← IO.FS.readFile hostWalker) (← IO.FS.readFile irq) (← IO.FS.readFile execution) do
      throw (IO.userError "Unexpected CLI atomic order or execution policy")
  let args := if mandatory then (args.drop 1).take (if hosted then 6 else args.length) else args
  let [core, wire, machine, walker, access, loans] := args
    | throw (IO.userError "Expected ordering, wire, projection, walker, access and loan sources")
  let some () := guards mandatory hosted typed (← IO.FS.readFile walker) (← IO.FS.readFile access) (← IO.FS.readFile loans)
    | throw (IO.userError "Unexpected atomic order or guest backing guard")
  let some r := rust (← IO.FS.readFile core) (← IO.FS.readFile wire)
    | throw (IO.userError "Unexpected Rust atomic order syntax")
  let some s := omega (← IO.FS.readFile machine)
    | throw (IO.userError "Unexpected Omega atomic order syntax")
  unless review r && review s do throw (IO.userError "Unreviewed atomic order policy")
  IO.println "Both decoded atomic order matrices match the verified policy."
