import PsiHostedAdmission

open Omega.Synchronization.Compiler.Hosted

-- Accept only the exact signature, one match, numeric literal pairs,
-- two result expressions and the mandatory catch-all. This reader is
-- deliberately narrower than Rust's pattern language.
private def byte (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (n < 256 && toString n == s)
  return n

private def arm (line : String) : Option ((Nat × Nat) × Bool) := do
  let [key, result] := line.splitOn ") => " | none
  let [tag, fact] := key.splitOn ", " | none
  guard (tag.startsWith "        (")
  let dormant ← match result with
    | "true," => some false
    | "!live," => some true
    | _ => none
  return ((← byte (tag.drop 9).toString, ← byte fact), dormant)

-- The strict-only revision has no fallback. Keep its source contract
-- separate and require both exact empty-report exits on split-mode hosts.
private def hostedBranch := r#"    pub(super) fn prepare_hosted(
        instance: TerminalInstance<'host, 'artifact>,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        cohort: Option<semantic_vocabulary::MachineId>,
        installed_entry: semantic_vocabulary::MachineId,
        adapters: &InstalledAdapters,
        strict_serial: bool,
    ) -> Result<Self, TerminalRuntimeError> {
        let program = instance.program();
        let closed = program
            .closed_module()
            .map_err(TerminalRuntimeError::Requirements)?;
        if !std::ptr::eq(program.module(), closed.module())
            || closed.semantic_bytes() != artifact.semantic_bytes()
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "Psi synchronization admission requires the exact installed program",
            ));
        }
        let closed_module = artifact.closed_module().module();
        let ordinary_root = Some(terminal_psi::TargetMachineCallable::Machine(
            installed_entry,
        ));
        if strict_serial || module_requires_serial_admission(closed_module, ordinary_root) {
            return Self::prepare(instance, artifact, cohort, adapters);
        }
        let Some(projection) = Projection::capture(&instance, cohort, adapters) else {
            return Ok(Self {
                instance,
                report: String::new(),
            });
        };
        if projection.check().is_err() {
            return Ok(Self {
                instance,
                report: String::new(),
            });
        }
        if !projection.matches(closed_module) {
            return Err(TerminalRuntimeError::InvalidProvision(
                "Psi synchronization admission requires matching calls and provider bindings",
            ));
        }
        Ok(Self {
            instance,
            report: projection.report(),
        })
    }

"#

-- The sealed storage fact needs a matching local adapter and no
-- competing provider. Check the capture and replay arms together.
private def storageCapture (predicate : String) := r#"        let mut exits = Vec::new();
        let entry = instance.visit_synchronization_bindings(
            cohort,
            &adapters.descriptors,
            &adapters.numeric,
            &adapters.timers,
            &adapters.synchronous,
            |owner, row, fact, provider| {
                // An absent ordinary import alone (253) never authorizes a
                // call. Require the authenticated operation and the very
                // ledger resolver installed by this host before issuing 12.
                let module = instance.program().module();
                let fact = match row {
                    terminal_codec::SynchronizationRow::BoundaryCall(boundary)
                        if module
                            .boundary_machine(boundary)
                            .is_some_and(|declaration| {
                                TerminalInstance::"# ++ predicate ++ r#"(module, declaration)
                            }) =>
                    {
                        if fact != 253
                            || provider.is_some()
                            || !instance.uses_local_storage(boundary, adapters.storage())
                        {
                            complete = false;
                            return;
                        }
                        12
                    }
                    _ => fact,
                };
                let tag = row.tag();
"#

private def parse (splitMode legacy storage : Bool) (predicate source : String) : Option Policy := do
  let [_, _] := source.splitOn r#"        let catalog = if computed {
            module
                .execution
                .callables
                .descriptors
                .iter()
                .map(|d| d.machine.get())
                .collect()
        } else {
            Vec::new()
        };
"# | none
  let [_, _] := source.splitOn r#"            if !expanded && self.bodies[slot].rows.contains(&(111, 10)) {
                pending.extend(self.catalog.iter().filter_map(|id| lookup(*id)));
                expanded = true;
            }
"# | none
  let [_, _] := source.splitOn r#"        let mut present = false;
        let mut required = false;
        for (slot, body) in self.bodies.iter().enumerate() {
            if body.rows.contains(&(111, 10)) {
                present = true;
                required |= live[slot];
            }
"# | none
  let [_, _] := source.splitOn r#"        if present == self.catalog.is_empty()
            || !self
                .catalog
                .iter()
                .all(|id| lookup(*id).is_some_and(|target| !required || live[target]))
        {
            return Err(invalid);
        }
"# | none
  let [_, _] := source.splitOn (r#"fn resolution(exit: bool, fact: u8, target: u64) -> bool {
    match (exit, fact) {
        (false, 2) | (true, 3) => target != 0,
        (false, 4 | 6 | 8 | "# ++ (if legacy then "" else "11 | 12 | 13 | ") ++ r#"253) | (true, 5) => target == 0,
        _ => false,
    }
}

"#) | none
  let capture := r#"                if let terminal_codec::SynchronizationRow::ProcessExit(id) = row {
                    let Some(required) = row.exit_requirement(instance.program().module()) else {
                        complete = false;
                        return;
                    };
                    exits.push((id.get(), required.get()));
                }
"#
  guard (!storage || (source.splitOn (storageCapture predicate ++ capture)).length == 2)
  guard (legacy || ((source.splitOn capture).length == 2 &&
    (source.splitOn "        let mut exits = self.exits.iter();\n").length == 2))
  let [_, _] := source.splitOn r#"                if let Some(key) = row.boundary_slot() {
                    let value = (fact, provider.map_or(0, |machine| machine.get()));
                    if bindings.insert(key, value).is_some_and(|old| old != value) {
                        complete = false;
                    }
                }
"# | none
  let [_, _] := source.splitOn r#"        let offers: std::collections::BTreeSet<_> = module
            .interfaces
            .provider_candidates
            .iter()
            .map(|row| (row.boundary.get(), row.candidate.get()))
            .collect();
        let mut used = std::collections::BTreeSet::new();
"# | none
  let [_, _] := source.splitOn (r#"                        let key = row.boundary_slot().expect("boundary row");
                        let Some(&(fact, target)) = self.bindings.get(&key) else {
                            complete = false;
                            return;
                        };
                        used.insert(key);
"# ++ (if legacy then "" else r#"                        if key.1 {
                            let Some(required) = row.exit_requirement(module) else {
                                complete = false;
                                return;
                            };
                            if exits.next() != Some(&(key.0, required.get()))
                                || (fact == 3 && required != boundary_id)
                            {
                                complete = false;
                                return;
                            }
                        }
                        if (fact == 13) != module.activation_operation(boundary_id).is_some() {
                            complete = false;
                        }
                        if fact == 12
                            && !module.boundary_machine(boundary_id).is_some_and(|boundary| {
                                match &boundary.declaration {
                                    Some(callable) => callable.execution.placement_operation().is_some()"# ++
      (if storage then "\n                                        || TerminalInstance::" ++ predicate ++ "(module, boundary)" else "") ++ r#",
                                    None => terminal_semantics::static_reach::is_generated_accessor_boundary(module, boundary_id),
                                }
                            })
                        {
                            complete = false;
                        }
"#) ++ r#"                        if !resolution(key.1, fact, target) {
                            complete = false;
                        }
                        if target != 0 {
                            if !offers.contains(&(key.0, target)) {
                                complete = false;
                            }
                            body.calls.push(target);
                        }
"#) | none
  let [_, _] := source.splitOn (r#"        let computed = expected.iter().any(|body| body.rows.contains(&(111, 10)));
        let same_catalog = if computed {
            self.catalog.iter().copied().eq(module
                .execution
                .callables
                .descriptors
                .iter()
                .map(|d| d.machine.get()))
        } else {
            self.catalog.is_empty()
        };
"# ++ (if legacy then r#"        complete && same_catalog && used.len() == self.bindings.len() && self.bodies == expected
"# else r#"        complete
            && exits.next().is_none()
            && same_catalog
            && used.len() == self.bindings.len()
            && self.bodies == expected
"#) ++ r#"    }

"#) | none
  let [_, _] := source.splitOn (r#"pub(super) struct Invocation<'host, 'artifact> {
    instance: TerminalInstance<'host, 'artifact>,
    report: String,
}

impl<'host, 'artifact> Invocation<'host, 'artifact> {
    pub(super) fn prepare(
        instance: TerminalInstance<'host, 'artifact>,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        cohort: Option<semantic_vocabulary::MachineId>,
        adapters: &InstalledAdapters,
    ) -> Result<Self, TerminalRuntimeError> {
        let program = instance.program();
        let closed = program
            .closed_module()
            .map_err(TerminalRuntimeError::Requirements)?;
        if !std::ptr::eq(program.module(), closed.module())
            || closed.semantic_bytes() != artifact.semantic_bytes()
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "Psi synchronization admission requires the exact installed program",
            ));
        }
        let projection = Projection::capture(&instance, cohort, adapters).ok_or(
            TerminalRuntimeError::InvalidProvision(
                "Psi synchronization admission refused an incomplete installation",
            ),
        )?;
        projection.check()?;
        if !projection.matches(artifact.closed_module().module()) {
            return Err(TerminalRuntimeError::InvalidProvision(
                "Psi synchronization admission requires matching calls and provider bindings",
            ));
        }
        Ok(Self {
            instance,
            report: projection.report(),
        })
    }

"# ++ (if splitMode then hostedBranch else "") ++ r#"    pub(super) fn invoke(
        &mut self,
        work: &mut terminal_work::WorkMeter,
    ) -> Result<TerminalExecutionStatus, TerminalInstanceError> {
        self.instance.invoke(work)
    }

    pub(super) fn instance(&self) -> &TerminalInstance<'host, 'artifact> {
        &self.instance
    }

    pub(super) fn finish(self) -> String {
        self.report
    }
}
"#) | none
  let [_, body] := source.splitOn "\nfn allowed(" | none
  let [rules, _] := body.splitOn "\n        _ => false,\n    }\n}\n" | none
  let "tag: u8, fact: u8, live: bool) -> bool {" :: "    match (tag, fact) {" :: lines :=
    rules.splitOn "\n" | none
  lines.mapM arm

-- The launch review separately checks complete files. Make the obligations
-- at the resolver boundary explicit so a digest refresh alone cannot drop one.
private def sealedStorage (input : String) : Bool := Id.run do
  let [_, region] := input.splitOn "    pub fn is_sealed_storage_run(" | return false
  let [body, resolver] := region.splitOn "    pub fn uses_local_storage(" | return false
  let [localGuard, bind] := resolver.splitOn "    pub fn bind_storage_resolver(" | return false
  let once := fun (s token : String) => (s.splitOn token).length == 2
  let contracts := ["byte_run_initialize", "zeroed_run_initialize", "byte_run_retire", "run_slice"]
  return contracts.all (fun name => once body ("terminal_semantics::" ++ name ++
           "_contract(types, boundary).is_ok()")) &&
    ["ByteRunOperation::InitializeZeroedBytes", "CheckedBoundaryExecution::ZeroedRun { .. }",
     "ByteRunOperation::RetireByteRun | ByteRunOperation::RetirePlainRun",
     "CheckedBoundaryExecution::RunSlice(_)", "_ => false,"].all (once body) &&
    ["std::ptr::addr_eq(installed, resolver)", "!execution.boundary_supplies.contains_key(&boundary)",
     "&& !execution.external_bindings.contains_key(&boundary)",
     "&& !self.program.program.has_provider(&boundary)"].all (once localGuard) &&
    once bind "if self.invoked || self.closed || self.storage_resolver.is_some() {" &&
    once bind "self.storage_resolver = Some(resolver);"

def main (args : List String) : IO Unit := do
  let splitMode := args.head? == some "--split"
  let legacy := splitMode || args.head? == some "--v62"
  let typed := args.head? == some "--typed-cli"
  let storage := typed || args.head? == some "--hosted-cli"
  let predicate := if typed then "is_sealed_storage_run" else "is_sealed_byte_run"
  let sources := if typed then args.drop 2 else if legacy || storage then args.drop 1 else args
  let [path, caller] := sources | throw (IO.userError "Expected the Rust host decision and invocation sources")
  if typed then
    let some instancePath := args[1]? | throw (IO.userError "Missing installed storage source")
    unless sealedStorage (← IO.FS.readFile (System.FilePath.mk instancePath)) do
      throw (IO.userError "Unreviewed Rust sealed storage resolver")
  let host ← IO.FS.readFile caller
  let [_, _] := host.splitOn (r#"pub(crate) fn execute_installed_mode(
    host: HostedTerminalProgram<'_>,
    installation: TerminalRuntimeSupplies,
    quantum: std::num::NonZeroU64,
    mode: ObservationMode,
"# ++ (if splitMode then "    strict_serial: bool,\n" else "") ++ r#") -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    // Public embedders may pass supplies admitted for a different request.
    // Rebuild the expected selection from this host. Only the linked code
    // observations come from the embedder, and admission rechecks them.
    if host.admit_runtime_supplies(installation.native_code_layouts())? != installation {
        return Err(TerminalRuntimeError::InvalidProvision(
            "installed Psi supplies differ from the receiving host request",
        ));
    }
    let cohort_entry = host.cohort_entry;
    let scalar_admission = host
        .request
        .provisions
        .and_then(|provisions| provisions.scalar_applications());
    let program = host
        .program()
        .with_execution_context(Some(&installation), scalar_admission);
    let request = host.into_request();
    let callable_analysis = program.callable_analysis_for_installation(Some(&installation));
    execute_installed_with_analysis_mode(
        &program,
        cohort_entry,
        request,
        installation,
        &callable_analysis,
        quantum,
        mode,
"# ++ (if splitMode then "        strict_serial,\n" else "") ++ r#"    )
}
"#) | throw (IO.userError "Unexpected Rust invocation supplies")
  let [_, _] := host.splitOn ((if splitMode then r#"    let mut invocation = serial::Invocation::prepare_hosted(
        instance,
        request.artifact,
        cohort_entry,
        installed_entry.machine,
        &adapters,
        strict_serial,
    )?;
"# else r#"    let mut invocation =
        serial::Invocation::prepare(instance, request.artifact, cohort_entry, &adapters)?;
"#) ++ r#"    let first_quantum = request.work_budget.min(quantum.get());
    let mut remaining = request.work_budget - first_quantum;
    let mut work = terminal_work::WorkMeter::with_budget(first_quantum);
    if matches!(mode, ObservationMode::Branches) {
        work.profile_branches(
            request.artifact.view().identity(),
            request.artifact.semantic_module(),
        );
    }
    let mut work_suspensions = 0u64;
    let mut component_suspensions = 0u64;
    let status = loop {
        let status = invocation
            .invoke(&mut work)
            .map_err(TerminalRuntimeError::Execution)?;
        if !matches!(status, TerminalExecutionStatus::SponsorExhausted(_)) || remaining == 0 {
            break status;
        }
        work_suspensions += 1;
        component_suspensions +=
            u64::from(invocation.instance().active_component_invocation_count() != 0);
        let additional = remaining.min(quantum.get());
        remaining -= additional;
        work.replenish(additional).map_err(|_| {
            TerminalRuntimeError::InvalidProvision("sponsor work replenishment overflows")
        })?;
    };
"#) | throw (IO.userError "Unexpected Rust invocation loop")
  unless (host.splitOn ".invoke(").length == 2 &&
      (host.splitOn "serial::Invocation::prepare").length == 2 do
    throw (IO.userError "Unexpected Rust invocation site")
  let source ← IO.FS.readFile path
  if splitMode then
    let [_, _] := host.splitOn r#"pub fn execute_installed(
    host: HostedTerminalProgram<'_>,
    installation: TerminalRuntimeSupplies,
    quantum: std::num::NonZeroU64,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    execute_installed_mode(host, installation, quantum, ObservationMode::Capture, false)
}

pub fn execute_installed_strict_serial(
    host: HostedTerminalProgram<'_>,
    installation: TerminalRuntimeSupplies,
    quantum: std::num::NonZeroU64,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    execute_installed_mode(host, installation, quantum, ObservationMode::Capture, true)
}

pub fn execute_installed_streaming(
    host: HostedTerminalProgram<'_>,
    installation: TerminalRuntimeSupplies,
    quantum: std::num::NonZeroU64,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    execute_installed_mode(host, installation, quantum, ObservationMode::Stream, false)
}

"#
      | throw (IO.userError "Unexpected Rust invocation mode")
    let [_, _] := host.splitOn r#"    let synchronization_dispatch = invocation.finish();
    host.finish_native_provider()?;
    Ok(TerminalRuntimeObservation {
        synchronization_dispatch,
"#
      | throw (IO.userError "Unexpected Rust invocation report")
    let [_, _] := source.splitOn r#"pub(super) fn module_requires_serial_admission(
    module: &terminal_psi::TerminalModule,
    root: Option<terminal_psi::TargetMachineCallable>,
) -> bool {
    terminal_codec::first_disallowed_ordinary_row(module, root).is_some()
}

"#
      | throw (IO.userError "Unexpected Rust decision syntax")
  let some rules := parse splitMode legacy storage predicate source | throw (IO.userError "Unexpected Rust decision syntax")
  let expected := if legacy then reviewed.filter (fun row => row.1 != (38,11) && row.1 != (38,12) && row.1 != (38,13) && row.1 != (127,14)) else reviewed
  unless rules == expected && (legacy || review rules) do throw (IO.userError "Unreviewed Rust admission table")
  IO.println "Reviewed Rust serial admission, ownership and invocation loop."
