import PsiSelfPublication

open Omega.Synchronization.Compiler.LocalPsi

-- The five refusal expressions are parsed by the proof module. The
-- surrounding source checks are drift alarms, supplemented by whole-file
-- pins. They do not justify arbitrary syntax or an unreviewed binary.
private def once (s p : String) : Bool := (s.splitOn p).length == 2

private def between (s first last : String) : Option String := do
  let [_,after] := s.splitOn first | none
  let [before,_] := after.splitOn last | none
  return before

private def squash (s : String) : String :=
  String.intercalate " " (((s.splitOn "\n").map fun line => line.trimAscii.toString).filter (· != ""))

private def fields : List String :=
  ["service", "boundary_machine", "boundary_demand", "boundary_candidate",
   "boundary_envelope", "provider_selection", "provider_export", "external_provider",
   "provider_candidate", "provider_instance_requirements", "callable_descriptor"]

private def policy (source : String) : Option (List Test) := do
  let decl ← between source "machine local_declarations(" "\npublic machine admit_local_publication("
  let expr := String.intercalate " && " (fields.map fun name => "counts." ++ name ++ "_count == 0")
  guard (fields.length == 11 && squash decl == "counts: @|catalog|::ModuleSectionCounts ) -> bool { " ++ expr ++ " }")
  let fn ← between source "public machine admit_local_publication(" "\nmachine write_sync_layout_machines("
  let [setup,rest] := fn.splitOn "            transition {\n" | none
  let [clauses,finish] := rest.splitOn "                _ -> {\n" | none
  guard (squash setup == squash r#"    bytes: @[u8],
    expected: @|closed|::TerminalPsiIdentity,
    entry: u64,
    machines: u64
) -> LocalPublication {
    mutable identities: [|prefix|::IdentitySlot; 8192];
    mutable declarations: [u8; 65536];
    mutable metadata: |publication|::PublishedEntryMetadata;
    mutable tables: |catalog|::ModuleCatalogTables;
    match |mi|::read(bytes, |closed|::default_load_limits(), @mutable identities[..], @mutable declarations[..], @mutable metadata, @mutable tables) {
        |mi|::ModuleInspection::Module { summary } -> {
            let start: u64 = summary.sections.semantic_start;
            let len: u64 = summary.sections.semantic_len;
            let selected: u64 = match summary.entry {
                |prefix|::CallableEntry::Machine { id } -> id,
                _ -> 0u64
            };
            let identity: |closed|::TerminalPsiIdentity = |closed|::TerminalPsiIdentity {
                vocabulary_marker: summary.identity.vocabulary_marker,
                program_fingerprint: summary.identity.program_fingerprint
            };"#)
  guard (squash finish == squash r#"let scope: |closed|::InvocationCodeScope = |closed|::InvocationCodeScope { has_scope: false, owner_token: 0u64 };
                    LocalPublication::Admitted { module: |closed|::closed_local(identity, scope, start, len) }
                }
            }
        },
        _ -> LocalPublication::Refused
    }
}"#)
  let body ← between source "public machine synchronization_free(" "\n// Stage 07 publishes"
  guard (once body "summary.matched_seal_count != summary.seal_count" &&
    once body "observe_global_sync_rows(summary, machines, @mutable stats," &&
    once body "scan_machines_sync(semantic, machines, false, |machine_body|::SYNC_SCAN_STATS, @mutable stats, @mutable unused[..0u64], 0u64);" &&
    once body "stats.out_ok && stats.rows > 0u64 && stats.obligations == 0u64 && !stats.has_slots")
  parsePolicy ((clauses.trimAscii.toString.splitOn "\n").map fun line => line.trimAscii.toString)

private def caller (source : String) : Bool :=
  let fn := (between source "public machine publish_for_entry(" "\n    machine translate_machines(").getD ""
  once source "result: failed_publish_result(error_code, entry_machine_id, machine_count)," &&
  once source "publish_for_entry(resolved, typed, program, verdict, custody, \"\", workspace, output)" &&
  once source "let custody_result: CanonicalPsiCustodyPublishResult = publish_canonical_psiart_with_custody(" &&
  once fn "ok: true," && once fn "let machine_count: u64 = program.machine_count as u64;" &&
  once fn "let entry_id: u64 = select_entry(resolved, program, entry_name);" &&
  once (squash fn) (squash r#"workspace.input.entry = |semantic_prefix|::CallableEntry::Machine { id: entry_id };
    let published: |canonical_publish|::CanonicalPublishResult = |canonical_publish|::publish_canonical_psiart_v4(
        @workspace.input,
        @mutable workspace.scratch,
        output
    );
    transition !published.ok || published.written == 0u64 || published.written > output.length {
        true -> failed_custody_result(CANONICAL_PUB_ENCODE_FAILED, entry_id, machine_count),
        false -> {
            let expected: |closed_module|::TerminalPsiIdentity = |closed_module|::TerminalPsiIdentity {
                vocabulary_marker: VOCABULARY_MARKER_V4,
                program_fingerprint: published.fingerprint
            };
            match |report|::admit_local_publication(
                    @output[..published.written],
                    @expected,
                    entry_id,
                    machine_count
                ) {
                |report|::LocalPublication::Refused ->
                    failed_custody_result(CANONICAL_PUB_ENCODE_FAILED, entry_id, machine_count),
                |report|::LocalPublication::Admitted { module } ->
                    CanonicalPsiCustodyPublishResult {
                        result: CanonicalPsiPublishResult {
                            ok: true,
                            error_code: CANONICAL_PUB_OK,
                            written: published.written,
                            entry_machine_id: entry_id,
                            machine_count: machine_count
                        },
                        fingerprint: published.fingerprint,
                        closed_module: module
                    }
            }"#)

private def envelope (s : String) : Bool :=
  once s "|stage07_canonical|::publish_canonical_psiart(" &&
  once s "|stage07_canonical|::publish_for_entry(" &&
  once s "ok: published.result.ok," && once s "written: published.result.written," &&
  once s "entry_machine_id: published.result.entry_machine_id," &&
  once s "fingerprint: published.fingerprint"

-- The command checks below are drift alarms alongside whole-file pins.
-- In particular, successful preparation of an explicit Build is *not*
-- successful compilation. Both hosted commands still refuse that branch.
private def checkRoute (label source : String) (required : List String)
    (mutations : List (String × String)) : IO Nat := do
  let text := squash source
  let phrases := required.map squash
  let accepts := fun s => phrases.all (once s)
  for phrase in phrases do
    unless once text phrase do throw (IO.userError s!"Changed {label} route near {phrase.take 80}")
  for (before, after) in mutations do
    if accepts (text.replace before after) then
      throw (IO.userError s!"Accepted {label} change at {before}")
  return mutations.length

private def selfRoutes (omega : System.FilePath) (front stage : String) : IO Unit := do
  let source := omega / "source"
  let commands := source / "application/commands"
  let verdict ← IO.FS.readFile (source / "subsystems/compiler/source-to-psi/representations/checked-program/checked_program_verdict.omg")
  let mut count ← checkRoute "checked verdict" verdict
    ["public machine is_admitted( verdict: @CheckedProgramVerdict ) -> bool {
        verdict.admitted && verdict.refusal.kind == CHECK_REFUSAL_NONE }"]
    [("verdict.admitted &&", "true &&"), ("&& verdict.refusal.kind", "|| verdict.refusal.kind")]
  count := count + (← checkRoute "stage 07" stage
    ["transition !|checked_verdict|::is_admitted(verdict) {
        true -> failed_custody_result(CANONICAL_PUB_NOT_ADMITTED, 0u64, 0u64), false -> {"]
    [("!|checked_verdict|::is_admitted(verdict)", "false")])
  count := count + (← checkRoute "source envelope" front
    ["transition parse_result {
        |syntax|::ParseResult::Complete -> check_parsed_text(source, workspace),
        _ -> { workspace.verdict.admitted = false; ParseThroughCheckResult::ParseFailed { result: parse_result } } }",
     "workspace.verdict.admitted = false;
        resolve_parsed_file(source, @workspace.parsed.roots, @mutable workspace.resolved);",
     "transition check_lowered(@workspace.lowered, @workspace.typed, @mutable workspace.verdict) {
        true -> ParseThroughCheckResult::Complete,
        false -> ParseThroughCheckResult::CheckRefused { refusal: workspace.verdict.refusal } }",
     "let check_res: ParseThroughCheckResult = parse_through_check_text(source, workspace);
        transition check_res { ParseThroughCheckResult::Complete ->
          |stage07_canonical|::publish_canonical_psiart(
            @workspace.resolved, @workspace.typed, @workspace.lowered, @workspace.verdict, publish_workspace, output ),",
     "transition entry_name.length > 0 && target != 0 && direct_application(@workspace.parsed.roots, workspace, 0) {
        true -> { let published: |stage07_canonical|::CanonicalPsiCustodyPublishResult = |stage07_canonical|::publish_for_entry(
          @workspace.resolved, @workspace.typed, @workspace.lowered, @workspace.verdict, @custody, entry_name,
          @mutable publish_workspace.publication, output );"]
    [("workspace.verdict.admitted = false; ParseThroughCheckResult", "ParseThroughCheckResult"),
     ("workspace.verdict.admitted = false; resolve_parsed_file", "resolve_parsed_file"),
     ("false -> ParseThroughCheckResult::CheckRefused", "false -> ParseThroughCheckResult::Complete"),
     ("@workspace.verdict, publish_workspace", "@previous.verdict, publish_workspace"),
     ("@workspace.verdict, @custody", "@previous.verdict, @custody")])
  count := count + (← checkRoute "command inputs" (← IO.FS.readFile (commands / "compile.omg"))
    ["match blocks? |inventory|::admit(inputs, result, @path[..]) {
        true -> blocks? compile_batch(rows, dirs.batch, result, entry, @path[..], request, inputs, @mutable slots[0]),
        false -> false }",
     "match name_start <= end && end <= path.length {
        true -> blocks? |build|::load(inputs, @path[..name_start], @path[..end], entry, request.verbose, project),
        false -> false }",
     "match project.loaded && name_start <= end && end <= path.length {
        true -> blocks? |build|::plan_target(project, entry, @path[name_start..end], @rows[index], request),
        false -> false }",
     "count > 0 -> false,
        request.mode in |compile|::ProjectBuildModeKind::EmitPsi -> blocks? |build|::save_portable(project, rows, request.psi),"]
    [("|inventory|::admit(inputs, result, @path[..])", "true"),
     ("|build|::load(inputs, @path[..name_start]", "|build|::load(inputs, @path[..0]"),
     ("project.loaded &&", "true &&"), ("count > 0 -> false,", "count > 0 -> true,")])
  count := count + (← checkRoute "selected imports" (← IO.FS.readFile (commands / "build_inputs.omg"))
    ["inventory.count > 0 && !contains (@inventory.paths[..inventory.used], @inventory.entries[..inventory.count], @path[start..], 0) -> false,
        _ -> blocks? lookup(path, start, start, start) in Member::File"]
    [("inventory.count > 0 && !contains", "false && !contains")])
  count := count + (← checkRoute "import capture" (← IO.FS.readFile (commands / "local_build_imports.omg"))
    ["!blocks? |inventory|::admits_import(inventory, @path[..end], start) -> false,
        _ -> { let loaded: |input|::Result = blocks? |input|::read(@path[..end]);"]
    [("!blocks? |inventory|::admits_import(inventory, @path[..end], start)", "false")])
  count := count + (← checkRoute "Build source retention" (← IO.FS.readFile (commands / "build_sources.omg"))
    ["workspace.source_length = 0; workspace.retained = 0;",
     "let result: |batch|::BatchResult = blocks? discover(prefix, inventory, workspace, 0);
        match result { |batch|::BatchResult::Complete { count } -> { workspace.retained = count; }, _ -> {} }; result",
     "!blocks? |local|::read(@workspace.requests, inventory, prefix, @mutable workspace.pool[..], @mutable workspace.captured, cursor) ->
        |batch|::BatchResult::InvalidSource,",
     "transition start <= end && scan_pages(workspace, start, end) {
        false -> |batch|::BatchResult::InvalidSource, true -> blocks? discover(prefix, inventory, workspace, limit) }"]
    [("workspace.retained = 0;", ""), ("inventory, prefix, @mutable workspace.pool", "other, prefix, @mutable workspace.pool"),
     ("scan_pages(workspace, start, end)", "true")])
  count := count + (← checkRoute "Build command" (← IO.FS.readFile (commands / "build_command.omg"))
    ["project.checked = false; let loaded: |input|::Result = blocks? |input|::read(manifest_path);",
     "match parsed && project.roots.free_build_machine_count == 0 && project.roots.free_main_machine_count <= 1 {
        true -> { project.checked = |frontend|::check_parsed_text(source, @mutable project.workspace) in |frontend|::ParseThroughCheckResult::Complete; }, false -> {} };",
     "match parsed && project.roots.free_build_machine_count > 0 {
        true -> blocks? retain_build( SourceCommand::Build { verbose: verbose }, display_path, source,
          @project.workspace.parsed.roots, prefix, inventory, @mutable project.build_inputs ), false -> parsed }",
     "transition blocks? |build_sources|::retain(source, roots, prefix, inventory, inputs) {
        |batch|::BatchResult::Complete { .. } -> true,",
     "plan.stage_selection.has_build_root -> {
        let outcome: BuildInputResult = prepare_build(@plan, logical_path, @mutable project.build_inputs, @mutable project.workspace);
        report_build_input_error(SourceCommand::Build { verbose: false }, display_path, outcome, @project.build_inputs);
        false },",
     r#"!project.checked -> failure("omega: could not check the selected source"),"#,
     "let product: |executable|::Outcome = |executable|::emit_default_application(
        @project.workspace, slot, request.mode in |compile|::ProjectBuildModeKind::EmitPsi,
        @mutable project.emission, @mutable project.image[..] );
        blocks? publish_product(product, project, directory, false, false)"]
    [("project.checked = false;", ""), ("free_build_machine_count == 0", "true"),
     ("roots, prefix, inventory, inputs", "roots, prefix, other, inputs"),
     ("outcome, @project.build_inputs); false", "outcome, @project.build_inputs); true"),
     ("!project.checked ->", "false ->"), ("|executable|::emit_default_application(", "unchecked(")])
  count := count + (← checkRoute "run" (← IO.FS.readFile (commands / "run.omg"))
    ["blocks? compile_and_run( @resolved[..name_start], @resolved[..end], @resolved[name_start..end],
        @storage[..length], target, budget, @mutable slots[0] )",
     "plan.stage_selection.has_build_root -> {
        let inventory: |capture|::Inventory = |capture|::Inventory { .. };
        transition blocks? |project|::retain_build( |project|::SourceCommand::Run, display_path, source,
            @scratch.frontend_workspace.parsed.roots, prefix, @inventory, @mutable scratch.build_inputs ) {
          false -> |run_policy|::compile_failure_exit_status(true, false),
          true -> { let outcome: |project|::BuildInputResult = |project|::prepare_build(
            @plan, logical_path, @mutable scratch.build_inputs, @mutable scratch.frontend_workspace );
            |project|::report_build_input_error(|project|::SourceCommand::Run, display_path, outcome, @scratch.build_inputs);
            |run_policy|::compile_failure_exit_status(true, false) } } },",
     r#"!(|frontend|::check_parsed_text(source, @mutable scratch.frontend_workspace) in |frontend|::ParseThroughCheckResult::Complete) ->
          source_failure("could not check the selected source"),
        _ -> { let published: |frontend|::ApplicationPublication = |frontend|::publish_checked_application(
          "main", target, @scratch.frontend_workspace, @mutable scratch.publication_workspace,
          @mutable scratch.execution.artifact_bytes[..] );
        transition { !published.ok || published.written == 0 || published.written > MAX_RUN_ARTIFACT_BYTES ->
          source_failure("could not compile the selected program entry to checked Psi"),
        _ -> { scratch.execution.vm.cpu_observations = cpu_observations(target, false);
          let event: |engine|::RunEvent = |engine|::execute_compilation(
          @scratch.execution.artifact_bytes[..published.written], published.fingerprint, published.entry_machine_id, budget,"#,
     "|engine|::execute_artifact( @scratch.artifact_bytes[..length], limits, @hex[..manifest_len],
        |targets|::profile_target_name(target), budget,"]
    [("@resolved[..name_start], @resolved[..end]", "@resolved[..0], @resolved[..end]"),
     ("outcome, @scratch.build_inputs); |run_policy|::compile_failure_exit_status(true, false)",
      "outcome, @scratch.build_inputs); 0i32"),
     ("|frontend|::check_parsed_text(", "unchecked("), ("!published.ok", "false"),
     ("[..published.written]", "[..]"), ("published.fingerprint", "other.fingerprint"),
     ("published.entry_machine_id", "0"), ("@hex[..manifest_len]", "@hex[..0]")])
  count := count + (← checkRoute "default application" (← IO.FS.readFile (source / "application/source_to_native/application_image.omg"))
    [r#"let published: |frontend|::ApplicationPublication = |frontend|::publish_checked_application(
        "main", slot.owner, checked, @mutable workspace.publication, @mutable workspace.artifact[..] );
        transition { portable -> verify_portable_application(published, slot.owner, workspace),
        !published.ok || published.written == 0 || published.written > workspace.artifact.length -> Outcome::PublicationFailed,
        _ -> emit_native( @workspace.artifact[..published.written], slot.owner, published.entry_machine_id,
          published.fingerprint, @mutable workspace.backend_workspace, image ) }"#,
     "transition |verify|::verify_psiart_v4_module(@workspace.artifact[..published.written], @policy, @mutable workspace.verification) {",
     "transition summary.entry_machine_id == published.entry_machine_id && |closed|::digest32_eq(
        @summary.program_fingerprint, @published.fingerprint ) {
        true -> Outcome::Portable { length: published.written, manifest: summary.artifact_identity },
        false -> Outcome::IdentityMismatch }"]
    [("|frontend|::publish_checked_application(", "unchecked("),
     ("verify_portable_application(published, slot.owner", "verify_portable_application(published, 0"),
     ("@workspace.artifact[..published.written]", "@workspace.artifact[..]"),
     ("@summary.program_fingerprint, @published.fingerprint", "@published.fingerprint, @published.fingerprint")])
  let engine ← IO.FS.readFile (source / "subsystems/interpreter/engine.omg")
  let [_, entries] := engine.splitOn "public machine execute_compilation("
    | throw (IO.userError "Missing or ambiguous compilation execution path")
  count := count + (← checkRoute "interpreter entry" entries
    ["!same_fingerprint(@summary.identity.program_fingerprint, @fingerprint, 0) -> RunEvent::ManifestMismatch,",
     "id != bound_entry -> RunEvent::NoTargetEntry,
        _ -> execute_selected(@artifact[start..start + length], @summary, tables, work_budget, vm)",
     "let entry: u64 = |contracts|::entry_for_execution(semantic, @summary.counts, tables, target);
        transition entry == 0u64 { true -> RunEvent::NoTargetEntry, false -> {
          mutable selected: |mi|::ModuleSummary = summary;
          selected.entry = |prefix|::CallableEntry::Machine { id: entry };
          execute_selected(semantic, @selected, tables, work_budget, vm) } }",
     "transition { !|report|::synchronization_free(semantic, selected, tables) -> RunEvent::SynchronizationRefused,
        init(semantic, selected, tables, work_budget, vm) != INIT_OK -> RunEvent::Malformed { code: 138u8 },
        _ -> step_until_event(semantic, selected, tables, vm) }"]
    [("program_fingerprint, @fingerprint, 0", "program_fingerprint, @fingerprint, 32"),
     ("id != bound_entry", "false"), ("@artifact[start..start + length]", "@artifact[..]"),
     ("execute_selected(semantic, @selected", "execute_selected(semantic, @summary"),
     ("!|report|::synchronization_free(semantic, selected, tables)", "false")])
  IO.println s!"Checked self-host publication routes and refused {count} command and verdict changes."

-- Both compiler routes have to attach the decision before returning the
-- output. Check the independent Rust preparations, component rosters, direct
-- and reloaded cohorts, and exact agreement before sharing a portable file.
private def rust (checked output : String) : Bool :=
  once checked "self.prepare_for(PublicationPurpose::Program)" &&
  once checked "if self.purpose != PublicationPurpose::Program {" &&
  once (squash checked) "match purpose { PublicationPurpose::Program => { terminal_codec::admit_psi_publication(module.module()) .map_err(PublicationError::Semantic)?; } PublicationPurpose::PackageReview => { module .review_package_inventory() .map_err(PublicationError::Semantic)?; } }" &&
  once output "terminal_codec::admit_psi_publication(self.artifact.semantic_module())?;" &&
  once output "for component in execution.components()? {\n                terminal_codec::admit_psi_publication(component.artifact().semantic_module())?;" &&
  once output "pub fn into_loaded(self) -> Result<LoadedPsiProgram, String> {\n        self.admit_publication()?;" &&
  once output "pub fn spill(self) -> Result<SpilledPsiProgram, String> {\n        self.admit_publication()?;" &&
  once output "decoded.manifest().identity() != expected_identity" &&
  once output "if !execution.matches_artifact(&self.artifact) {\n                return Err(" &&
  once output "let components = components?;" &&
  once output "Ok(LoadedPsiProgram {" &&
  once output "let artifact = reload_psi_artifact(&self.psi_path, self.expected_identity)?;\n        if artifact.view().identity() != self.expected_semantic {" &&
  once output "let decoded = reload_psi_artifact(path, spilled.expected_identity())?;" &&
  once output "RetainedPsiProgram::from_cohort_parts(decoded, None).into_loaded()?;" &&
  once output "spilled.reload(component.authorized_artifact())?;" &&
  once (squash output) "RuntimeExecutionProvisions::from_plan( provisions.plan.clone(), components, )" &&
  once (squash output) "RetainedPsiProgram { artifact, execution_provisions, } .into_loaded()" &&
  once output "let (first, rest) = products" &&
  once output "terminal_codec::admit_psi_publication(artifact.semantic_module())?;\n        if !path" &&
  once output "other.manifest() != expected_manifest || other.to_bytes() != bytes" &&
  once output "terminal_codec::admit_psi_publication(root.psi_artifact().semantic_module())?;" &&
  once output "for component in components {\n            terminal_codec::admit_psi_publication(component.artifact().semantic_module())?;"

-- Detect drift in the implementation of Cohort.matchesPlan and the
-- retention layout. The record is observational. The runtime checks
-- the actual plan and artifact independently before admitting the call.
private def providerRoutes (omega : System.FilePath) : IO Unit := do
  let rust := omega / "source-rust"
  let rt := rust / "subsystems/compiler/psi-to-native/verification/runtime-publication"
  let plan ← IO.FS.readFile (rt / "runtime_provisions.rs")
  let [_,methods] := plan.splitOn "impl<A> NativeRuntimePlan<A> {" |
    throw (IO.userError "Changed runtime plan")
  let mut count ← checkRoute "plan" methods
    ["pub fn matches_artifact(&self, artifact: &terminal_codec::CanonicalTerminalArtifact) -> bool {
       self.identity == artifact.view().identity() && &self.manifest == artifact.manifest().identity().as_bytes() }"]
    [("self.identity == artifact.view().identity()", "true"),
     ("&& &self.manifest", "|| &self.manifest"), ("artifact.manifest().identity().as_bytes()", "&self.manifest")]
  count := count + (← checkRoute "provisions" (← IO.FS.readFile (rt / "publication.rs"))
    ["pub fn matches_artifact(&self, artifact: &terminal_codec::CanonicalTerminalArtifact) -> bool {
       self.plan.matches_artifact(artifact) }",
     "let components = validate_component_roster(&plan, components.iter().map(AsRef::as_ref))
        .map(|()| components); Self { plan, components }",
     "if authorized.identity() != self.expected_identity || artifact.view().identity() != self.expected_semantic {
        return Err(",
     "self.components.as_deref().map_err(|reason| *reason)"]
    [("self.plan.matches_artifact(artifact)", "true"), ("validate_component_roster(&plan,", "unchecked(&plan,"),
     ("authorized.identity() != self.expected_identity", "false"),
     ("artifact.view().identity() != self.expected_semantic", "false"), (".map_err(|reason| *reason)", ".ok()")])
  count := count + (← checkRoute "runtime" (← IO.FS.readFile (rust / "subsystems/interpreter/host/src/execution/execution.rs"))
    ["if let Some(provisions) = request.provisions && !provisions.matches_artifact(request.artifact) {
        return Err(TerminalRuntimeError::InvalidProvision(",
     ".is_some_and(|provisions| provisions.entry() != entry.terminal_entry())",
     "&& provisions.target_slot().owner.target_name() != target"]
    [("!provisions.matches_artifact(request.artifact)", "false"), ("provisions.entry() !=", "provisions.entry() =="),
     ("target_name() != target", "target_name() == target")])
  count := count + (← checkRoute "identity record" (← IO.FS.readFile (rust / "application/src/execution/retained_artifacts.rs"))
    [r#"let semantic = program.artifact.view().identity();
       let mut identity = [0u8; 66];
       identity[..2].copy_from_slice(&semantic.vocabulary_marker.get().to_le_bytes());
       identity[2..34].copy_from_slice(semantic.program_fingerprint.as_bytes());
       identity[34..].copy_from_slice(program.artifact.manifest().identity().as_bytes());
       std::fs::write(directory.join("psi.identity"), identity).map_err(RunError::ReferenceOutput)?;"#,
     r#"std::fs::write(directory.join("program.oterm"), program.artifact.to_bytes())"#]
    [("66]", "65]"), ("to_le_bytes", "to_be_bytes"), ("identity[2..34]", "identity[0..32]"),
     ("program.artifact.manifest().identity()", "other.identity()"), ("psi.identity", "other"),
     ("program.artifact.to_bytes()", "other.to_bytes()")])
  IO.println s!"Refused {count} provider binding and identity record changes."

-- A drift check for the Rust package route. The mathematical result is
-- proved separately in PsiCallbackReview and PsiReceiver.
private def receiverRoutes (omega : System.FilePath) : IO Unit := do
  let src := omega / "source-rust"
  let compiler := src / "subsystems/compiler"
  let stage := compiler / "source-to-psi/pipeline/03_check/07_checked-program-to-psi/src"
  let checked ← IO.FS.readFile (compiler / "source-to-psi/representations/checked-program/checked_program.rs")
  let output ← IO.FS.readFile (compiler / "build/publication/output.rs")
  unless rust checked output do throw (IO.userError "Changed Rust publication gate")
  let mut count := 0
  for text in ["admit_psi_publication(module.module())", "self.prepare_for(PublicationPurpose::Program)",
      "self.purpose != PublicationPurpose::Program", "review_package_inventory()"] do
    if rust (checked.replace text "unchecked") output then throw (IO.userError "Accepted changed publication")
    count := count + 1
  count := count + (← checkRoute "package purpose" (← IO.FS.readFile (compiler / "source-to-psi/driver/driver.rs"))
    ["if matches!(entry, ProductEntry::PackageReview) && checked.terminal_publication.accepted()?.entry().is_none() { checked.terminal_publication.review_package(",
     "} else { product.publish(&checked, timings) }"]
    [("ProductEntry::PackageReview", "ProductEntry::BuildBindings"), ("entry().is_none()", "entry().is_some()"), ("product.publish(", "product.review_package(")])
  count := count + (← checkRoute "publication cache" (← IO.FS.readFile (stage / "source/publication.rs"))
    ["self.publish_for( PublicationPurpose::Program, optimizations, authority, timings, )",
     "self.publish_for( PublicationPurpose::PackageReview, optimizations, authority, timings, )",
     "self.retain(purpose, optimizations, || { let produced = self.accepted()?.prepare_for(purpose, None, timings)?.publish(timings)?;",
     "if retained.purpose != purpose { return Err("]
    [("PublicationPurpose::Program", "PublicationPurpose::PackageReview"), ("retained.purpose != purpose", "false"),
     ("prepare_for(purpose,", "prepare_for(other,")])
  count := count + (← checkRoute "checked image" (← IO.FS.readFile (stage / "production/accepted.rs"))
    ["|| self.closure.prepare_for(purpose),"] [("prepare_for(purpose)", "prepare_for(other)")])
  count := count + (← checkRoute "receiver pin" (← IO.FS.readFile (src / "subsystems/package-manager/dependencies/reviewed_host_packages.rs"))
    ["if !path.is_absolute() { return Err(", "if crate::digest_encoder::content_identity(&bytes) != expected { return Err(",
     "PackageLock::recover_text(text, limits) .map(|lock| Self { lock, approved_digest: expected, })",
     "pub fn approved_digest(&self) -> [u8; 32] { self.approved_digest }"]
    [("!path.is_absolute()", "false"), ("!= expected", "== expected"), ("approved_digest: expected", "approved_digest: other")])
  count := count + (← checkRoute "saved provider" (← IO.FS.readFile (src / "application/src/saved_program/saved_program.rs"))
    ["ReviewedHostPackages::open(Path::new(&path), digest.to_str().unwrap_or_default())",
     "Some(packages) => packages .providers(profile) .map(|providers| providers.for_program(program))",
     "installation: installation(&program, profile, packages)?,"]
    [("Path::new(&path)", "other"), ("providers.for_program(program)", "providers.for_program(other)"),
     ("profile, packages)?", "profile, None)?")])
  count := count + (← checkRoute "saved admission" (← IO.FS.readFile (src / "application/src/execution/compilation.rs"))
    ["let host = crate::saved_program::configured_host_packages()?;
      let product = crate::saved_program::prepare(
      artifact, profile, host.as_ref(), ExecutionProduct::Runtime, )",
     "receiver_lock: host.as_ref().map(|packages| packages.approved_digest()),", "receiver_lock: None,"]
    [("host.as_ref()", "None"), ("packages.approved_digest()", "other"), ("receiver_lock: None,", "receiver_lock: dummy,")])
  count := count + (← checkRoute "receiver evidence" (← IO.FS.readFile (src / "application/src/execution/retained_artifacts.rs"))
    [r#"if let Some(pin) = product.receiver_lock {
       let mut receiver = [0u8; 98];
       receiver[..66].copy_from_slice(&identity);
       receiver[66..].copy_from_slice(&pin);
       std::fs::write(directory.join("psi.receiver"), receiver)"#]
    [("..66", "..65"), ("&pin", "&dummy"), ("psi.receiver", "other")])
  let codec := compiler / "psi/artifact/codec"
  let sync ← IO.FS.readFile (codec / "synchronization.rs")
  count := count + (← checkRoute "registration" sync
    ["if module.entry.is_some() { return Err(", "review_registrations(module) .map_err(",
     "if applications.insert(slot, app).is_some() { return Err(",
     "if binder.invokes_synchronously { return Err(",
     "let slot = (machine.id, op.id, binder.static_machine_ordinal); let app = applications .remove(&slot)",
     "if !app.entry_admitted", "callable.source.contract != app.published_contract",
     "module.identities.text(inbound_abi.declaring_application) != Some(app.calling_owner_application.as_str())",
     "let (Some(body), None) = (bodies.next(), bodies.next()) else { return Err(",
     "p.boundary == inbound.id && p.candidate == body.id", "if !applications.is_empty() { return Err(",
     "if !interfaces.callback_applications.is_empty() || has_registrar(module) { emit(Other(152)); }"]
    [("module.entry.is_some()", "false"), ("review_registrations(module)", "Ok(())"),
     ("insert(slot, app).is_some()", "insert(slot, app).is_none()"), ("binder.invokes_synchronously", "false"),
     ("binder.static_machine_ordinal", "0"), ("remove(&slot)", "get(&slot)"),
     ("!app.entry_admitted", "false"), ("!= app.published_contract", "== app.published_contract"),
     ("inbound_abi.declaring_application", "other"), ("bodies.next()", "None"),
     ("p.candidate == body.id", "true"), ("!applications.is_empty()", "false"), ("has_registrar(module)", "false")])
  count := count + (← checkRoute "policy closure" sync
    ["review_inventory(module)?; let mut roots", "if let Ok(TargetMachineCallable::Machine(id)) = instance.policy && instance.policy_declaration.is_ok() { roots.push(id);",
     "let mut pending = roots.clone();",
     "a.registrar_machine == id || machine.declaration.as_ref() == Some(&a.body)",
     "action.invoked_machine().is_some()", "if op.suspension_crossing.is_some() || !policy_operation(&op.kind)",
     "if let Some(callee) = op.kind.direct_callee() { pending.push(callee); }",
     "operation(kind) == SynchronizationRow::Other(0) && matches!("]
    [("review_inventory(module)?;", ""), ("instance.policy_declaration.is_ok()", "true"),
     ("roots.clone()", "vec![]"), ("a.registrar_machine == id", "false"),
     ("Some(&a.body)", "None"), ("action.invoked_machine().is_some()", "false"),
     ("!policy_operation(&op.kind)", "false"), ("pending.push(callee);", ""), ("Other(0) &&", "Other(77) &&")])
  count := count + (← checkRoute "closed policy" (← IO.FS.readFile (codec / "closed_module.rs"))
    ["package_policies: None,", "if self.requires_host_trust() { return Err(",
     "let policies = crate::synchronization::package_policies(self.module())?;
      self.package_policies = Some(policies.into());",
     "self.package_policies .as_ref() .is_some_and(|roots| roots.binary_search(&entry).is_ok())"]
    [("package_policies: None,", "package_policies: received,"), ("self.requires_host_trust()", "false"),
     ("package_policies(self.module())", "package_policies(other)"), ("roots.binary_search(&entry).is_ok()", "true")])
  count := count + (← checkRoute "interpreter" (← IO.FS.readFile (src / "subsystems/interpreter/embedding/program/execution.rs"))
    ["crate::float_result_policy::FloatEvaluation::CompileTime => {
      if self .closed_module() .is_ok_and(|closed| closed.admits_package_policy(entry)) {
      None } else { terminal_codec::first_unreviewed_publication_row(self.module(), root) } }
      crate::float_result_policy::FloatEvaluation::Runtime => {
      terminal_codec::first_unreviewed_row(self.module(), root) }",
     "if unreviewed.is_some() { return Err(", "self.check_synchronization_rows_with(entry, execution.float_evaluation)?;"]
    [("admits_package_policy(entry)", "admits_package_policy(other)"),
     ("first_unreviewed_publication_row(self.module(), root)", "None"),
     ("first_unreviewed_row(self.module(), root)", "None"), ("unreviewed.is_some()", "false"),
     ("entry, execution.float_evaluation", "entry, other")])
  IO.println s!"Checked Rust receiver publication and refused {count} route changes."

def main (args : List String) : IO Unit := do
  if let ["--receiver", path] := args then return ← receiverRoutes (System.FilePath.mk path)
  let [path] := args | throw (IO.userError "Expected an Omega checkout")
  let omega := System.FilePath.mk path
  let root := omega / "source/subsystems/compiler"
  let compiler := omega / "source-rust/subsystems/compiler"
  let checked ← IO.FS.readFile (compiler / "source-to-psi/representations/checked-program/checked_program.rs")
  let output ← IO.FS.readFile (compiler / "build/publication/output.rs")
  unless rust checked output do throw (IO.userError "Changed Rust publication gate")
  let codec ← IO.FS.readFile (root / "psi/artifact/codec/inspection/module_psi_report.omg")
  let stage ← IO.FS.readFile (root / "source-to-psi/pipeline/03_check/07_checked-program-to-psi/publish_canonical_psiart.omg")
  let front ← IO.FS.readFile (root / "source-to-psi/source_to_psi_envelope.omg")
  unless policy codec == some tests do throw (IO.userError "Changed local synchronization policy")
  unless caller stage do throw (IO.userError "Changed local publication decision")
  unless envelope front do throw (IO.userError "Changed application or source publication")
  selfRoutes omega front stage
  providerRoutes omega
  let changes := [
    (0, "counts.provider_candidate_count == 0", "true"),
    (0, "summary.sections.has_publication", "true"),
    (0, "len > bytes.length - start", "false"),
    (0, "selected != entry", "false"),
    (0, "summary.counts.machine_count != machines", "false"),
    (0, "psi_identity_eq(@identity, expected)", "psi_identity_eq(@identity, @identity)"),
    (0, "!synchronization_free(@bytes[start..start + len], @summary, @tables)", "false"),
    (0, "stats.obligations == 0u64", "true"), (0,"!stats.has_slots","true"),
    (0, "stats.rows > 0u64","true"), (0,"!local_declarations(@summary.counts)","false"),
    (0, "closed_local(identity, scope, start, len)", "closed_local(identity, scope, 0, len)"),
    (1, "@output[..published.written]", "@output[..]"),
    (1, "written: published.written,", "written: output.length,"),
    (1, "closed_module: module", "closed_module: empty_closed_module_meta()"),
    (2, "ok: published.result.ok,", "ok: true,"),
    (2, "|stage07_canonical|::publish_for_entry(", "unchecked("),
    (3, "admit_psi_publication(module.module())", "unchecked(module.module())"),
    (3, "self.prepare_for(PublicationPurpose::Program)", "self.prepare_for(PublicationPurpose::PackageReview)"),
    (3, "self.purpose != PublicationPurpose::Program", "false"),
    (3, "review_package_inventory()", "unchecked(&module)"),
    (4, "admit_psi_publication(self.artifact.semantic_module())", "unchecked()"),
    (4, "component.artifact().semantic_module()", "root.psi_artifact().semantic_module()"),
    (4, "self.admit_publication()?;", ""),
    (4, "decoded.manifest().identity() != expected_identity", "false"),
    (4, "execution.matches_artifact(&self.artifact)", "true"),
    (4, "let components = components?;", "let components = components.unwrap_or_default();"),
    (4, "execution.components()?", "execution.components().unwrap_or_default()"),
    (4, "artifact.view().identity() != self.expected_semantic", "false"),
    (4, "spilled.expected_identity()", "self.expected_identity"),
    (4, "from_cohort_parts(decoded, None).into_loaded()?", "unchecked(decoded)"),
    (4, "spilled.reload(component.authorized_artifact())?", "unchecked()"),
    (4, "provisions.plan.clone()", "other"),
    (4, ".into_loaded()", ".unchecked()"),
    (4, "other.to_bytes() != bytes", "false"),
    (4, "admit_psi_publication(artifact.semantic_module())", "unchecked()"),
    (4, "admit_psi_publication(root.psi_artifact().semantic_module())", "unchecked()")]
  for (i,x,y) in changes do
    let passed := match i with
      | 0 => policy (codec.replace x y) == some tests
      | 1 => caller (stage.replace x y)
      | 2 => envelope (front.replace x y)
      | 3 => rust (checked.replace x y) output
      | _ => rust checked (output.replace x y)
    if passed then throw (IO.userError s!"Accepted publication change at {x}")
  IO.println s!"Parsed local publication policy and refused {changes.length} publication changes."
