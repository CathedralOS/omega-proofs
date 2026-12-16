import PsiReopen

open Omega.Synchronization.Compiler Omega.Synchronization.Compiler.LocalPsi

-- Reopen.interpreted fixes the complete ordered branch sequence. The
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
  ["boundary_demand", "boundary_candidate",
   "boundary_envelope", "provider_selection", "provider_export", "external_provider",
   "provider_candidate", "provider_instance_requirements", "callable_descriptor"]

private def policy (hosted : Bool) (source : String) : Option (List String) := do
  let decl ← between source "machine uninstalled_declarations(" "\npublic machine admit_local_publication("
  let expr := String.intercalate " && " (fields.map fun name => "counts." ++ name ++ "_count == 0")
  guard (fields.length == 9 && squash decl == "counts: @|catalog|::ModuleSectionCounts ) -> bool { " ++ expr ++ " }")
  let wrapper ← between source "public machine admit_local_publication(" "\npublic data ReopenedPublication"
  guard (squash wrapper == squash r#"bytes: @[u8], expected: @|closed|::TerminalPsiIdentity,
    entry: u64, machines: u64 ) -> LocalPublication {
    match reopen_publication(bytes, expected, entry, machines, 0, 0) {
      ReopenedPublication::Refused -> LocalPublication::Refused,
      ReopenedPublication::Checked { module } -> LocalPublication::Admitted { module: module }
    }
}"#)
  let fn ← between source "public machine reopen_publication(" "\nmachine write_sync_machines("
  let [setup,rest] := fn.splitOn "            transition {\n" | none
  let [clauses,finish] := rest.splitOn "                _ -> {\n" | none
  let header := if hosted then r#"
    bytes: @[u8],
    expected: @|closed|::TerminalPsiIdentity,
    entry: u64,
    machines: u64,
    services: u64,
    requirements: u64
) -> ReopenedPublication {
    mutable scratch: ReopenWorkspace;
    reopen_publication_in(bytes, expected, entry, machines, services, requirements, @mutable scratch)
}

// Publication owns the catalog until the just-written prefix is checked.
// A subsequent publication can reuse the same storage, including after refusal.
public data ReopenWorkspace {
    identities: [|prefix|::IdentitySlot; 8192];
    declarations: [u8; 65536];
    metadata: |publication|::PublishedEntryMetadata;
    tables: |catalog|::ModuleCatalogTables;
}

public machine reopen_publication_in(
    bytes: @[u8],
    expected: @|closed|::TerminalPsiIdentity,
    entry: u64,
    machines: u64,
    services: u64,
    requirements: u64,
    scratch: @mutable ReopenWorkspace
) -> ReopenedPublication {
    match |mi|::read(
            bytes,
            |closed|::default_load_limits(),
            @mutable scratch.identities[..],
            @mutable scratch.declarations[..],
            @mutable scratch.metadata,
            @mutable scratch.tables
        ) {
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
            };"# else r#"    bytes: @[u8],
    expected: @|closed|::TerminalPsiIdentity,
    entry: u64,
    machines: u64,
    services: u64,
    requirements: u64
) -> ReopenedPublication {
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
            };"#
  guard (squash setup == squash header)
  guard (squash finish == squash r#"let scope: |closed|::InvocationCodeScope = |closed|::InvocationCodeScope { has_scope: false, owner_token: 0u64 };
                    ReopenedPublication::Checked { module: |closed|::closed_local(identity, scope, start, len) }
                }
            }
        },
        _ -> ReopenedPublication::Refused
    }
}"#)
  let brief ← between source "public machine synchronization_free(" "\n// Each boundary call contributes"
  guard (squash brief == squash r#"semantic: @[u8],
    summary: @|mi|::ModuleSummary,
    tables: @|catalog|::ModuleCatalogTables
) -> bool {
    matches_sync_obligation_count(semantic, summary, tables, 0)
}"#)
  let body ← between source "public machine matches_sync_obligation_count(" "\n// Stage 07 publishes"
  guard (once body "summary.matched_seal_count != summary.seal_count" &&
    once body "observe_global_sync_rows(summary, machines, @mutable stats," &&
    once body "scan_machines_sync(semantic, machines, false, |machine_body|::SYNC_SCAN_STATS, @mutable stats, @mutable unused[..0u64], 0u64);" &&
    once body "count == 0u64 || count > tables.machines.length -> false," &&
    once body "stats.out_ok && stats.rows > 0u64 && stats.obligations == expected_calls && stats.has_slots == (expected_calls != 0)")
  return ((clauses.trimAscii.toString.splitOn "\n").map fun line => line.trimAscii.toString)

private def caller (hosted : Bool) (source : String) : Bool :=
  let fn := (between source "public machine publish_for_entry(" "\n    machine translate_machines(").getD ""
  once source "result: failed_publish_result(error_code, entry_machine_id, machine_count)," &&
  once source "publish_for_entry(resolved, typed, program, verdict, custody, \"\", workspace, output)" &&
  once source "let custody_result: CanonicalPsiCustodyPublishResult = publish_canonical_psiart_with_custody(" &&
  once fn "ok: true," && once fn "let machine_count: u64 = program.machine_count as u64;" &&
  once fn "let entry: u64 = select_entry(resolved, program, entry_name);" &&
  once fn "publish_selected(resolved, typed, program, verdict, custody, entry, |typed_table|::TYPE_NONE, entry_name.length == 0, workspace, output)" &&
  once fn "!|boundary_calls|::publish_reach(program, resolved, entry_id, @mutable workspace.boundaries, @mutable workspace.input, 0)" &&
  (let expected := r#"workspace.input.entry = |semantic_prefix|::CallableEntry::Machine { id: entry_id };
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
            match |report|::reopen_publication(
                    @output[..published.written],
                    @expected,
                    entry_id,
                    machine_count,
                    workspace.input.service_count,
                    workspace.input.boundary_machine_count
                ) {
                |report|::ReopenedPublication::Refused ->
                    failed_custody_result(CANONICAL_PUB_ENCODE_FAILED, entry_id, machine_count),
                |report|::ReopenedPublication::Checked { module } ->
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
            }"#
   let expected := if hosted then
     expected.replace "reopen_publication(" "reopen_publication_in("
       |>.replace "workspace.input.boundary_machine_count" "workspace.input.boundary_machine_count, @mutable workspace.reopen"
     else expected
   once (squash fn) (squash expected))

private def envelope (s : String) : Bool :=
  once s "|stage07_canonical|::publish_canonical_psiart(" &&
  once s "|stage07_canonical|::publish_for_entry(" &&
  once (squash s) (squash "ApplicationPublication { ok: published.result.ok, written: published.result.written,
    entry_machine_id: published.result.entry_machine_id, fingerprint: published.fingerprint }") &&
  once (squash s) (squash r#"transition {
    !published.result.ok -> BuildPublication::Refused { status: published.result.error_code },
    published.result.entry_machine_id != (machine_id as u64) ->
      BuildPublication::Refused { status: |stage07_canonical|::CANONICAL_PUB_INVALID_ENTRY },
    published.result.written == 0 || published.result.written > output.length ->
      BuildPublication::Refused { status: |stage07_canonical|::CANONICAL_PUB_ENCODE_FAILED },
    _ -> BuildPublication::Published { machine_id: machine_id, machine_symbol: machine_symbol,
        build_plan_symbol: build_plan_symbol, written: published.result.written, fingerprint: published.fingerprint }
  }"#)

-- The command checks below are drift alarms alongside whole-file pins.
-- In particular, successful preparation of an explicit Build is *not*
-- successful compilation. Both hosted commands still refuse that branch.
-- Form the expected statements for the hosted revision. Always compare
-- against the actual unmodified source. Preserve the older edition.
private def revision (label text : String) : String :=
  match label with
  | "fresh verdict" =>
    text.replace "verdict.payload_case[index] = 0;"
      "verdict.moved_into_local[index] = 0; verdict.payload_case[index] = 0; verdict.literal_domain[index] = 0;"
  | "Build import qualification" =>
    text.replace "!|qualifiers|::product_only(" "(imports.capture_only || !|qualifiers|::product_only("
      |>.replace "generation) &&" "generation)) &&"
  | "inspection goals" =>
    text.replace "offset > section.length || n > section.length - offset"
      "link.fingerprint_start > section.length || section.length - link.fingerprint_start < 32 -> false, offset > link.fingerprint_start || n > link.fingerprint_start - offset"
      |>.replace "n > section.length - offset" "n > link.fingerprint_start - offset"
  | "command inputs" =>
    text.replace "compile_batch(rows," "compile_batch(artifact, rows,"
      |>.replace "plan_target(project, entry, @path[name_start..end]" "plan_target(project, entry, @path[..end], @path[name_start..end]"
  | "import capture" =>
    text.replace "start) -> false, _ -> { let loaded" "start) -> Stored::Unavailable, _ -> { let loaded"
  | "Build source retention" =>
    text.replace "match result { |batch|::BatchResult::Complete { count } -> { workspace.retained = count; }, _ -> {} }; result"
      "transition result { |batch|::BatchResult::Complete { count } -> { transition blocks? capture_successors(logical_path, prefix, inventory, workspace, 0) { false -> |batch|::BatchResult::PageCapacity, true -> { workspace.retained = count; result } } }, _ -> result }"
  | "Build command" =>
    text.replace "project.source_check = SourceCheck::Finished { outcome: |frontend|::check_parsed_text(source, @mutable project.workspace) }"
      "let checked: |frontend|::ParseThroughCheckResult = |frontend|::check_parsed_text(source, @mutable project.workspace); project.source_check = SourceCheck::Finished { outcome: checked, position: |diagnostics|::position(source, checked) }"
      |>.replace "true -> blocks? retain_build(" "true -> prefix.length < manifest_path.length && blocks? retain_build("
      |>.replace "@project.workspace.parsed.roots, prefix" "@project.workspace.parsed, @manifest_path[prefix.length..], prefix"
      |>.replace "roots, prefix, inventory, inputs" "parsed, logical_path, prefix, inventory, inputs"
      |>.replace "outcome, @project.build_inputs);" "outcome, @project.build_inputs, @project.execution.product_text[..]);"
      |>.replace "SourceCheck::Finished { outcome }" "SourceCheck::Finished { outcome,.. }"
      |>.replace "report_check_failure(project.source_check, @project.workspace" "report_check_failure(project.source_check, manifest_path, @project.workspace"
  | "run" =>
    text.replace "@scratch.frontend_workspace.parsed.roots, prefix" "@scratch.frontend_workspace.parsed, logical_path, prefix"
      |>.replace "report_build_input_error(|project|" "report_build_input_error( |project|"
      |>.replace "outcome, @scratch.build_inputs);" "outcome, @scratch.build_inputs, @scratch.execution.runtime.product_text[..] );"
  | "default application" =>
    text.replace "@mutable workspace.backend_workspace, image" "@mutable workspace.backend_workspace, @mutable workspace.verification.inspection, image"
  | "selected verifier entry" =>
    text.replace "@workspace.catalog_tables, @workspace.identity_slots" "@workspace.inspection.tables, @workspace.inspection.ids"
  | _ => text

private def route (hosted : Bool) (label source : String) (required : List String)
    (mutations : List (String × String)) : IO Nat := do
  let text := squash source
  let expect := if hosted then revision label else id
  let phrases := required.map (expect ∘ squash)
  let accepts := fun s => phrases.all (once s)
  for phrase in phrases do
    unless once text phrase do throw (IO.userError s!"Changed {label} route near {phrase.take 80}")
  for (before, after) in mutations do
    if accepts (text.replace (expect before) after) then
      throw (IO.userError s!"Accepted {label} change at {before}")
  return mutations.length

-- The report counts both exits and operations as 38. The independent
-- index consumes only call operations, in machine and block order.
private def requestRoutes (hosted : Bool) (source : System.FilePath) (engine : String) : IO Unit := do
  let checkRoute := route hosted
  let wire := source / "subsystems/compiler/psi/artifact/wire/codecs/sections/structure/machine_body_catalog.omg"
  let rows ← checkRoute "synchronization rows" (← IO.FS.readFile wire)
    ["mode == SYNC_SCAN_STATS -> match state.rows < MAX_U64 {
        false -> { state.out_ok = false; }, true -> { state.rows = state.rows + 1u64;
        match tag != 0u8 { true -> match state.obligations < MAX_U64 {
          false -> { state.out_ok = false; }, true -> { state.obligations = state.obligations + 1u64;",
     "mode == SYNC_SCAN_STATS -> { state.has_slots = true; },",
     "match mode != SYNC_SCAN_CONTROL { true -> sync_observe_row(state, out, mode, 38u8), false -> {} }",
     "op_tag == 35u8 -> {
        mutable id_reader: |wire|::WireReader = |wire|::WireReader { offset: op_tag_offset + 1u64 };
        let boundary: |wire|::ReadU64Result = |wire|::read_id(@mutable id_reader, bytes);
        match boundary.status != |codec|::CODEC_OK { true -> boundary.status, false -> {
          sync_observe_boundary(state, out, mode, boundary.value, false);",
     "sync_observe_boundary(state, out, mode, boundary.value, true);"]
    [("state.rows < MAX_U64", "true"), ("state.obligations < MAX_U64", "true"),
     ("match tag != 0u8", "match tag == 38u8"), ("state.has_slots = true", "state.has_slots = false"),
     ("mode, 38u8)", "mode, 0u8)"), ("boundary.value, false);", "boundary.value, true);"),
     ("boundary.value, true);", "boundary.value, false);")]
  let policies := source / "subsystems/compiler/psi/artifact/wire/foundation_validation/values/declaration_foundations"
  let entries ← checkRoute "entry identity" (← IO.FS.readFile (policies / "entry_contracts.omg"))
    ["slot >= count || slot >= tables.program_entry_contracts.length || identity_count > names.length -> 0,",
     "match |policy|::admitted(semantic, counts, tables, @names[..identity_count], selected.schema_declaration, selected.schema_application)"]
    [("identity_count > names.length", "false"), ("@names[..identity_count]", "names")]
  let schemas ← checkRoute "service schema" (← IO.FS.readFile (policies / "entry_policy.omg"))
    ["counts.service_schema_count > tables.service_schemas.length -> false,",
     "let requirements: Arrivals = resolve(@tables.service_schemas[..counts.service_schema_count], declaration, application, 0);",
     "rows[index].declaration == declaration && rows[index].application == application ->
        Arrivals { first: rows[index].first_requirement, second: rows[index].second_requirement }",
     "name.start < name.end && name.end <= semantic.length && name.end - name.start == expected.len &&
        |surface|::spans_equal_loop( semantic, name.start, expected.start, expected.len )",
     "transition remaining == 0 { true -> first_found && second_found,",
     "let requirement: u64 = signatures[slot].requirement_identity as u64;
        transition requirement < names.length { false -> false, true -> {
          let first: bool = matches(semantic, names[requirement], requirements.first);
          let second: bool = matches(semantic, names[requirement], requirements.second);
          seen[slot] = true;
          transition (first && first_found) || (second && second_found) { true -> false,"]
    [("counts.service_schema_count > tables.service_schemas.length", "false"),
     ("rows[index].application == application", "true"),
     ("second: rows[index].second_requirement", "second: rows[index].first_requirement"),
     ("name.end - name.start == expected.len", "true"), ("expected.start, expected.len", "name.start, expected.len"),
     ("first_found && second_found", "first_found || second_found"),
     ("requirement < names.length", "true"), ("names[requirement], requirements.second", "names[0], requirements.second"),
     ("(first && first_found) || (second && second_found)", "false")]
  let selected ← checkRoute "selected verifier entry"
    (← IO.FS.readFile (source / "subsystems/compiler/psi/verify/verify.omg"))
    ["|contracts|::entry_for_execution( @artifact_bytes[start..start + size], @summary.counts,
        @workspace.catalog_tables, @workspace.identity_slots[..], summary.identity_count, @name[..length] ) == entry_machine_id"]
    [("summary.identity_count, @name", "0, @name"), ("== entry_machine_id", "!= 0")]
  IO.println s!"Refused {entries + schemas + selected} entry identity and service schema changes."
  let sites ← checkRoute "request selection" (← IO.FS.readFile (source / "subsystems/interpreter/record_requests.omg"))
    ["site.machine_id != 0 && site.operation_id != 0 && site.boundary_id != 0 && scan(calls, site, 0, false)",
     "transition index == calls.length { true -> found, false -> { let row: Site = calls[index];
        transition { row.machine_id != site.machine_id || row.operation_id != site.operation_id ->
          scan(calls, site, index + 1, found),
          found || row.boundary_id != site.boundary_id -> false,
          _ -> scan(calls, site, index + 1, true) }"]
    [("site.machine_id != 0", "true"), ("site.operation_id != 0", "true"), ("site.boundary_id != 0", "true"),
     ("true -> found,", "true -> true,"), ("found || row.boundary_id", "false || row.boundary_id"),
     ("row.operation_id != site.operation_id", "false")]
  let services ← checkRoute "record service supply"
    (← IO.FS.readFile (source / "subsystems/interpreter/record_requests.omg"))
    ["reach == 0 && entries == 0 -> true,
        reach > calls.length || entries > calls.length || reach > boundaries.length || entries > boundaries.length -> false,
        start < contract.start || start >= contract.end || contract.end > semantic.length -> false,",
     "let bytes: @[u8] = @semantic[..contract.end];
        supplied(@mutable reader, bytes, boundaries, calls, reach) && supplied(@mutable reader, bytes, boundaries, calls, entries)",
     "count.status == |codec|::CODEC_OK && count.value == expected && services(reader, bytes, boundaries, calls, expected, 0)",
     "service.status != |codec|::CODEC_OK || service.value <= prior -> false,
        !present(boundaries, calls, service.value, 0) -> false,",
     "!found.found || found.index >= boundaries.length -> false,
        !boundaries[found.index].has_owning_service || boundaries[found.index].owning_service != service ->
        present(boundaries, calls, service, index + 1),",
     "boundaries[found.index].role == |calling|::BOUNDARY_ROLE_CALLABLE &&
        boundaries[found.index].requirement_kind == |calling|::BOUNDARY_REQUIREMENT_TRAIT"]
    [("reach == 0 && entries == 0", "reach == 0"), ("start >= contract.end", "false"),
     ("calls, reach) && supplied", "calls, reach) || supplied"), ("count.value == expected", "true"),
     ("service.value <= prior", "false"), ("!present(boundaries, calls, service.value, 0)", "false"),
     ("owning_service != service", "false"), ("BOUNDARY_ROLE_CALLABLE", "BOUNDARY_ROLE_VALUE")]
  let supply ← checkRoute "entry service check" engine
    ["!|requests|::supplies_services(semantic, @entry.contract, boundaries, calls) -> false,",
     "match count <= tables.boundary_machines.length {
        true -> accepts_record_entry(semantic, stypes, entry_m, input.record_type, @tables.boundary_machines[..count], calls),
        false -> false"]
    [("!|requests|::supplies_services", "|requests|::supplies_services"),
     ("@tables.boundary_machines[..count], calls)", "@tables.boundary_machines[..], calls)")]
  let index ← checkRoute "request index" engine
    ["let synthetic: bool = site.tag == 35u8 || site.tag == 93u8 || site.tag == 131u8;",
     "calls.length > 0 && synthetic && !index_request(semantic, machine_id, site, calls, seen) -> |codec|::CODEC_ERR_MALFORMED_STRUCTURAL,
      _ -> skip_ops_for_index(reader, semantic, machines, machine_id, calls, seen, remaining - 1u64)",
     "let at: u64 = $seen; transition {
        site.tag != 35u8 || !site.has_place || site.has_scalar || site.multiplicity != |tags|::MULTIPLICITY_UNRESTRICTED -> false,
        at >= calls.length -> false, _ -> { let row: |requests|::Site = calls[at];
        mutable reader: |wire|::WireReader = |wire|::WireReader { offset: site.payload };
        let boundary: |wire|::ReadU64Result = |wire|::read_id(@mutable reader, semantic);
        transition { boundary.status != |codec|::CODEC_OK || reader.offset > site.trailer_offset -> false,
        row.machine_id != machine_id || row.operation_id != site.id || row.boundary_id != boundary.value -> false,
        !|requests|::selected(calls, row) -> false, _ -> { $seen = at + 1; true }",
     "mutable seen: u64 = 0;
        let idx_status: u8 = index_all_machines(semantic, machines, calls, @mutable seen, vm, 0u64);
        transition idx_status == INIT_OK { false -> idx_status, true ->
          match seen == calls.length {
          true -> launch_entry(semantic, machines, stypes, id, input, spans, bytes, vm),
          false -> INIT_ERR_MALFORMED }"]
    [("calls.length > 0 && synthetic", "false"), ("site.tag != 35u8", "false"), ("calls[at]", "calls[0]"),
     ("row.machine_id != machine_id", "false"), ("row.operation_id != site.id", "false"),
     ("row.boundary_id != boundary.value", "false"), ("!|requests|::selected(calls, row)", "false"),
     ("$seen = at + 1;", "$seen = at + 2;"), ("seen == calls.length", "seen <= calls.length")]
  IO.println s!"Refused {rows + sites + services + supply + index} synchronization row and request index changes."

private def selfRoutes (hosted : Bool) (omega : System.FilePath) (front stage : String) : IO Unit := do
  let checkRoute := route hosted
  let source := omega / "source"
  let commands := source / "application/commands"
  let project := source / "application/project_build"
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
  count := count + (← checkRoute "command inputs" (← IO.FS.readFile (commands / "compile/compile.omg"))
    ["match blocks? |inventory|::admit(inputs, result, @path[..]) {
        true -> blocks? compile_batch(rows, dirs.batch, result, entry, @path[..], request, inputs, @mutable slots[0]),
        false -> false }",
     "match name_start <= end && end <= path.length {
        true -> blocks? |build|::load(inputs, @path[..name_start], @path[..end], entry, request.verbose, project),
        false -> false }",
     "match project.loaded && name_start <= end && end <= path.length {
        true -> blocks? |build|::plan_target(project, entry, @path[name_start..end], arguments, @rows[index], request),
        false -> false }",
     "count > 0 -> false,
        request.mode in |compile|::ProjectBuildModeKind::EmitPsi -> blocks? |build|::save_portable(project, rows, request.psi),"]
    [("|inventory|::admit(inputs, result, @path[..])", "true"),
     ("|build|::load(inputs, @path[..name_start]", "|build|::load(inputs, @path[..0]"),
     ("project.loaded &&", "true &&"), ("count > 0 -> false,", "count > 0 -> true,")])
  count := count + (← checkRoute "selected imports" (← IO.FS.readFile (project / "build_inputs.omg"))
    ["inventory.count > 0 && !contains (@inventory.paths[..inventory.used], @inventory.entries[..inventory.count], @path[start..], 0) -> false,
        _ -> blocks? lookup(path, start, start, start) in Member::File"]
    [("inventory.count > 0 && !contains", "false && !contains")])
  count := count + (← checkRoute "import capture" (← IO.FS.readFile (project / "local_build_imports.omg"))
    ["!blocks? |inventory|::admits_import(inventory, @path[..end], start) -> false,
        _ -> { let loaded: |input|::Result = blocks? |input|::read(@path[..end]);"]
    [("!blocks? |inventory|::admits_import(inventory, @path[..end], start)", "false")])
  count := count + (← checkRoute "Build source retention" (← IO.FS.readFile (project / "build_sources.omg"))
    ["workspace.source_length = 0; workspace.retained = 0;",
     "let result: |batch|::BatchResult = blocks? discover(prefix, inventory, workspace, 0);
        match result { |batch|::BatchResult::Complete { count } -> { workspace.retained = count; }, _ -> {} }; result",
     "!blocks? |local|::read(@workspace.requests, inventory, prefix, @mutable workspace.pool[..], @mutable workspace.captured, cursor) ->
        |batch|::BatchResult::InvalidSource,",
     "transition start <= end && scan_pages(workspace, start, end) {
        false -> |batch|::BatchResult::InvalidSource, true -> blocks? discover(prefix, inventory, workspace, limit) }"]
    [("workspace.retained = 0;", ""), ("inventory, prefix, @mutable workspace.pool", "other, prefix, @mutable workspace.pool"),
     ("scan_pages(workspace, start, end)", "true")])
  count := count + (← checkRoute "Build command" (← IO.FS.readFile (project / "project_build.omg"))
    ["project.source_check = SourceCheck::Pending; let loaded: |input|::Result = blocks? |input|::read(manifest_path);",
     "match parsed && project.roots.free_build_machine_count == 0 && project.roots.free_main_machine_count <= 1 {
        true -> { project.source_check = SourceCheck::Finished { outcome: |frontend|::check_parsed_text(source, @mutable project.workspace) }; }, false -> {} };",
     "match parsed && project.roots.free_build_machine_count > 0 {
        true -> blocks? retain_build( SourceCommand::Build { verbose: verbose }, display_path, source,
          @project.workspace.parsed.roots, prefix, inventory, @mutable project.build_inputs ), false -> parsed }",
     "transition blocks? |build_sources|::retain(source, roots, prefix, inventory, inputs) {
        |batch|::BatchResult::Complete { .. } -> true,",
     "plan.stage_selection.has_build_root -> {
        let outcome: BuildInputResult = evaluate_build( @plan, logical_path, arguments,
          @mutable project.build_inputs, @mutable project.workspace, @mutable project.emission.publication,
          @mutable project.emission.artifact[..], @mutable project.execution );
        report_build_input_error(SourceCommand::Build { verbose: false }, display_path, outcome, @project.build_inputs);
        false },",
     r#"let check_error: @[u8] = match project.source_check {
        SourceCheck::Pending -> "omega: could not check the selected source",
        SourceCheck::Finished { outcome } -> source_check_error(outcome) };"#,
     r#"match outcome { |frontend|::ParseThroughCheckResult::Complete -> "",
        |frontend|::ParseThroughCheckResult::ParseFailed { .. } -> "omega: source parsing failed","#,
     "check_error.length != 0 -> report_check_failure(project.source_check, @project.workspace, check_error),",
     r#"request.mode in |compile|::ProjectBuildModeKind::EmitPsi -> {
        mutable unused: [u8; 1];
        let product: |executable|::Outcome = |executable|::emit_default_application(
        @project.workspace, slot, true, @mutable project.emission, @mutable unused[..0] );
        blocks? publish_product(product, project, directory, false, false, "") },"#]
    [("project.source_check = SourceCheck::Pending;", ""), ("free_build_machine_count == 0", "true"),
     ("roots, prefix, inventory, inputs", "roots, prefix, other, inputs"),
     ("outcome, @project.build_inputs); false", "outcome, @project.build_inputs); true"),
     ("check_error.length != 0 ->", "false ->"), ("source_check_error(outcome)", "ignored"), ("|executable|::emit_default_application(", "unchecked(")])
  count := count + (← checkRoute "Build selection" (← IO.FS.readFile (project / "project_build.omg"))
    ["(workspace.lowered.machines[(id - 1) as u64].sym_id as u64) != symbol -> BuildInputResult::MissingBody,
      |frontend|::check_lowered(@workspace.lowered, @workspace.typed, @mutable workspace.verdict) -> {
        let admission: |receiver|::Admission = |receiver|::admit(
          @workspace.parsed.roots, entry, @workspace.resolved, @workspace.typed, symbol as u32 );
        transition admission { |receiver|::Admission::Admitted { build_symbol } -> {
          transition build_symbol > 0 && build_symbol <= (workspace.resolved.symbol_count as u64) {
            false -> BuildInputResult::InvalidSelection, true -> {
            let result: |frontend|::BuildPublication = |frontend|::publish_checked_build(
              id, symbol as u32, build_symbol as u32, |hosted|::HostTarget::profile(), workspace, publication, artifact );
            match result {
              |frontend|::BuildPublication::Refused { status } -> BuildInputResult::PublicationRefused { status: status },
              |frontend|::BuildPublication::Published { machine_id, written, fingerprint,.. } ->
                BuildInputResult::Activation {
                  result: |activation|::start(artifact, written, fingerprint, machine_id, arguments, runtime) }",
     "|receiver|::Admission::Refused { status } -> BuildInputResult::ReceiverRefused { status: status }"]
    [("!= symbol -> BuildInputResult::MissingBody", "!= symbol -> ignored"),
     ("|frontend|::check_lowered(", "unchecked("), ("|receiver|::admit(", "unchecked("),
     ("id, symbol as u32, build_symbol as u32", "id, symbol as u32, 0"),
     ("written, fingerprint, machine_id", "written, fingerprint, id")])
  count := count + (← checkRoute "Build invocation" (← IO.FS.readFile (project / "activation.omg"))
    ["written == 0 || written > artifact.length || machine_id == 0 -> |receiver|::Invocation::InvalidPublication,
      count > arguments.spans.length || used > arguments.bytes.length -> |receiver|::Invocation::Capacity,
      _ -> { workspace.vm.cpu_observations = |storage|::CpuFeatureObservations::Absent;
        |receiver|::invoke_compiled_build( @artifact[..written], fingerprint, machine_id as u64,
        @arguments.spans[..count], @arguments.bytes[..used], INVOCATION_WORK,"]
    [("written > artifact.length", "false"), ("@artifact[..written]", "artifact"),
     ("machine_id as u64", "0"), ("@arguments.bytes[..used]", "@arguments.bytes[..]")])
  count := count + (← checkRoute "Build receiver" (← IO.FS.readFile (project / "entry/activation/receiver_inputs.omg"))
    ["|prefix|::CallableEntry::Machine { id } -> id == selected && id != 0, _ -> false };
      transition { !bound || start > artifact.length || size > artifact.length - start -> Invocation::InvalidPublication,",
     "receiver == 0 || argument_index != 0 || length != spans.length || byte_count != bytes.length -> Invocation::InvalidReceiver,
      _ -> { let result: |engine|::RecordInvocation = |engine|::execute_record_with_contents(
        artifact, fingerprint, selected, receiver, initial.fields, spans, bytes, work_budget, identities,
        declaration_scratch, metadata, tables, vm );"]
    [("id == selected", "true"), ("!bound ||", ""), ("byte_count != bytes.length", "false"),
     ("artifact, fingerprint, selected, receiver", "artifact, fingerprint, 1, receiver")])
  count := count + (← checkRoute "run" (← IO.FS.readFile (commands / "run/run.omg"))
    ["blocks? compile_and_run( inventory, @resolved[..name_start], @resolved[..end], @resolved[name_start..end],
        @storage[..length], target, budget, tests, @mutable slots[0] )",
     "plan.stage_selection.has_build_root -> {
        transition blocks? |project|::retain_build( |project|::SourceCommand::Run, display_path, source,
            @scratch.frontend_workspace.parsed.roots, prefix, inventory, @mutable scratch.build_inputs ) {
          false -> |run_policy|::compile_failure_exit_status(true, false),
          true -> { let outcome: |project|::BuildInputResult = |project|::evaluate_build(
            @plan, logical_path, @inventory.arguments, @mutable scratch.build_inputs, @mutable scratch.frontend_workspace,
            @mutable scratch.publication_workspace, @mutable scratch.execution.artifact_bytes[..],
            @mutable scratch.execution.runtime );
            |project|::report_build_input_error(|project|::SourceCommand::Run, display_path, outcome, @scratch.build_inputs);
            |run_policy|::compile_failure_exit_status(true, false) } } },",
     r#"!(|frontend|::check_parsed_text(source, @mutable scratch.frontend_workspace) in |frontend|::ParseThroughCheckResult::Complete) ->
          source_failure("could not check the selected source"),"#,
     r#"tests -> { transition {
          scratch.frontend_workspace.parsed.roots.import_count != 0 -> source_failure("checking imported sources is unavailable"),
          slot.exists && !|executable|::check_default_application(@scratch.frontend_workspace, slot) ->
          source_failure("unsupported program entry contract"), _ -> 0i32 } },
        _ -> { let published: |frontend|::ApplicationPublication = |frontend|::publish_checked_application(
          "main", target, @scratch.frontend_workspace, @mutable scratch.publication_workspace,
          @mutable scratch.execution.artifact_bytes[..] );
        transition { !published.ok || published.written == 0 || published.written > MAX_RUN_ARTIFACT_BYTES ->
          source_failure("could not compile the selected program entry to checked Psi"),
        _ -> { scratch.execution.runtime.vm.cpu_observations = cpu_observations(target, false);
          let event: |engine|::RunEvent = |engine|::execute_compilation(
          @scratch.execution.artifact_bytes[..published.written], published.fingerprint, published.entry_machine_id, budget,"#,
     "|engine|::execute_artifact( @scratch.artifact_bytes[..length], limits, @hex[..manifest_len],
        |targets|::profile_target_name(target), budget,"]
    [("@resolved[..name_start], @resolved[..end]", "@resolved[..0], @resolved[..end]"),
     ("outcome, @scratch.build_inputs); |run_policy|::compile_failure_exit_status(true, false)",
      "outcome, @scratch.build_inputs); 0i32"),
     ("|frontend|::check_parsed_text(", "unchecked("), ("!published.ok", "false"),
     ("@inventory.arguments, @mutable scratch.build_inputs", "@other, @mutable scratch.build_inputs"),
     ("tests -> { transition", "false -> { transition"),
     ("[..published.written]", "[..]"), ("published.fingerprint", "other.fingerprint"),
     ("published.entry_machine_id", "0"), ("@hex[..manifest_len]", "@hex[..0]")])
  count := count + (← checkRoute "default application" (← IO.FS.readFile (source / "application/project_build/source_to_native/application_image.omg"))
    [r#"let published: |frontend|::ApplicationPublication = |frontend|::publish_checked_application(
        "main", slot.owner, checked, @mutable workspace.publication, @mutable workspace.artifact[..] );
        transition { portable -> verify_portable_application(published, slot.owner, workspace),
        !published.ok || published.written == 0 || published.written > workspace.artifact.length -> Outcome::PublicationFailed,
        _ -> emit_image( @workspace.artifact[..published.written], slot.owner, published.entry_machine_id,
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
  count := count + (← checkRoute "closed module" (← IO.FS.readFile
      (source / "subsystems/compiler/psi/artifact/codec/publication/closed_module.omg"))
    ["has_load_account: false, load_account: LoadAccount { limit: 0u64, used: 0u64 },
        contained: false, prep_ok: true",
     "has_load_account: true, load_account: account, contained: false, prep_ok: prep_ok",
     "public machine closed_requires_host_trust( m: @ClosedTerminalModuleMeta ) -> bool {
        m.has_load_account || m.contained }",
     "!closed_requires_host_trust(@m) -> ClosedTransitionResult { status: CLOSED_OK, module: m },
        _ -> admit_prepared(m, prep_units, false)",
     "m.contained -> ClosedTransitionResult { status: CLOSED_OK, module: m },
        _ -> admit_prepared(m, prep_units, true)",
     "match m.has_load_account { true -> { mutable acct: LoadAccount = m.load_account;
        let st: u8 = load_account_charge(@mutable acct, prep_units);
        match st == LOAD_OK && m.prep_ok { true -> ClosedTransitionResult { status: CLOSED_OK,
          module: ClosedTerminalModuleMeta { identity: m.identity, invocation: m.invocation,
            semantic_start: m.semantic_start, semantic_len: m.semantic_len,
            has_load_account: false, load_account: acct, contained: contained, prep_ok: true } },
          _ -> ClosedTransitionResult { status: CLOSED_ERR_PREP_FAILED, module: m } }"]
    [("prep_ok: prep_ok", "prep_ok: true"), ("has_load_account: true", "has_load_account: false"),
     ("m.has_load_account || m.contained", "m.contained"),
     ("!closed_requires_host_trust(@m)", "true"), ("m.contained -> ClosedTransitionResult", "true -> ClosedTransitionResult"),
     ("st == LOAD_OK && m.prep_ok", "st == LOAD_OK"), ("st == LOAD_OK && m.prep_ok", "m.prep_ok"),
     ("CLOSED_ERR_PREP_FAILED, module: m", "CLOSED_OK, module: m")])
  let engine ← IO.FS.readFile (source / "subsystems/interpreter/engine.omg")
  requestRoutes hosted source engine
  let [_, entries] := engine.splitOn "public machine execute_compilation("
    | throw (IO.userError "Missing or ambiguous compilation execution path")
  -- Ordinary compilation, its Build receiver and saved artifacts all pass
  -- zero sites. Explicit request embeddings use a different entry contract.
  count := count + (← checkRoute "interpreter entry" entries
    [r#"let calls: [|requests|::Site; 0] = [];
        execute_bound( artifact, fingerprint, bound_entry, work_budget, identities, declaration_scratch,
        metadata, tables, @mutable input, @empty[..0], "", @calls[..], vm )"#,
     "let calls: [|requests|::Site; 0] = []; match start_record_with_requests(
        artifact, fingerprint, bound_entry, receiver_type_id, fields, spans, bytes, @calls[..],
        work_budget, identities, declaration_scratch, metadata, tables, vm ) {
        RecordStart::Finished { invocation } -> invocation,
        RecordStart::Requested { .. } -> RecordInvocation { event: RunEvent::SynchronizationRefused, root_id: 0 } }",
     "let event: RunEvent = match receiver_type_id == 0 { true -> RunEvent::NoTargetEntry, false ->
        execute_bound( artifact, fingerprint, bound_entry, work_budget, identities, declaration_scratch,
        metadata, tables, @mutable input, spans, bytes, calls, vm ) };",
     "!same_fingerprint(@summary.identity.program_fingerprint, @fingerprint, 0) -> RunEvent::ManifestMismatch,
        input.record_type != 0 && summary.counts.boundary_machine_count != 0 && calls.length == 0 -> RunEvent::NoTargetEntry,
        calls.length != 0 && (input.record_type == 0 || summary.counts.boundary_machine_count == 0) -> RunEvent::NoTargetEntry,",
     "id != bound_entry -> RunEvent::NoTargetEntry,
        _ -> execute_selected(@artifact[start..start + length], @summary, tables, work_budget, input, spans, bytes, calls, vm)",
     r#"let entry: u64 = |contracts|::entry_for_execution(semantic, @summary.counts, tables, @identities[..], summary.identity_count, target);
        transition entry == 0u64 { true -> RunEvent::NoTargetEntry, false -> {
          mutable selected: |mi|::ModuleSummary = summary;
          selected.entry = |prefix|::CallableEntry::Machine { id: entry };
          mutable input: EntryInput = EntryInput { .. }; mutable empty: [|views|::FieldSpan; 1];
          let calls: [|requests|::Site; 0] = [];
          execute_selected(semantic, @selected, tables, work_budget, @mutable input, @empty[..0], "", @calls[..], vm) } }"#,
     "transition { !|report|::matches_sync_obligation_count(semantic, selected, tables, calls.length) -> RunEvent::SynchronizationRefused,
        init_with_requests(semantic, selected, tables, work_budget, input, spans, bytes, calls, vm) != INIT_OK -> RunEvent::Malformed { code: 138u8 },
        _ -> { let event: RunEvent = step_until_event(semantic, selected, tables, vm, calls, @mutable input.pending);"]
    [("@identities[..], summary.identity_count, target);", "@identities[..], 0, target);"),
     ("program_fingerprint, @fingerprint, 0", "program_fingerprint, @fingerprint, 32"),
     ("id != bound_entry", "false"), ("@artifact[start..start + length]", "@artifact[..]"),
     ("[|requests|::Site; 0] = []", "[|requests|::Site; 1] = [site]"),
     ("RecordStart::Requested { .. } -> RecordInvocation", "RecordStart::Requested { .. } -> ignored"),
     ("bytes, @calls[..], work_budget", "bytes, @sites[..], work_budget"),
     ("boundary_machine_count != 0 && calls.length == 0", "false"),
     ("execute_selected(semantic, @selected", "execute_selected(semantic, @summary"),
     ("!|report|::matches_sync_obligation_count(semantic, selected, tables, calls.length)", "false"),
     ("tables, calls.length) -> RunEvent::SynchronizationRefused", "tables, 0) -> RunEvent::SynchronizationRefused")])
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
  let checkRoute := route false
  let rust := omega / "source-rust"
  let rt := rust / "subsystems/compiler/psi-to-code/verification/runtime-publication"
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
  let checkRoute := route false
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

-- Only the inspection of evidence and the separation of native mechanisms
-- are in scope here. Goal generation and native lowering remain open.
private def hostChanges (hosted : Bool) (omega : System.FilePath) : IO Unit := do
  let checkRoute := route hosted
  let src := omega / "source"
  let psi := src / "subsystems/compiler/psi/artifact"
  let code := omega / "source-rust/subsystems/compiler/psi-to-code"
  let mut n ← checkRoute "private invocation" (← IO.FS.readFile (psi / "codec/publication/closed_module.omg"))
    ["machine valid_scope( scope: InvocationCodeScope ) -> bool { !scope.has_scope || scope.owner_token != 0 }",
     "true -> valid_scope(a) && a.owner_token == b.owner_token,",
     "!valid_scope(m.invocation) -> ClosedTransitionResult { status: CLOSED_ERR_REQUIRES_INVOCATION, module: m },
       !closed_requires_host_trust(@m) ->",
     "!valid_scope(m.invocation) -> ClosedTransitionResult { status: CLOSED_ERR_REQUIRES_INVOCATION, module: m },
       m.contained ->",
     "match m.invocation.has_scope && valid_scope(m.invocation) { true -> CLOSED_OK,"]
    [("scope.owner_token != 0","true"),("a.owner_token == b.owner_token","true"),
     ("!valid_scope(m.invocation) ->","false ->"),("m.invocation.has_scope &&","false ||")]
  n := n + (← checkRoute "fresh verdict" (← IO.FS.readFile (src /
    "subsystems/compiler/source-to-psi/representations/checked-program/checked_program_verdict.omg"))
    ["verdict.index_minimum_length[index] = 0; verdict.exact_arithmetic_proved[index] = false;
      verdict.moved_into_argument[index] = 0; verdict.payload_case[index] = 0; clear_bounds(verdict, index + 1u64)"]
    [("index_minimum_length[index] = 0","index_minimum_length[index] = 1"),
     ("moved_into_argument[index] = 0","moved_into_argument[index] = 1"),("payload_case[index] = 0","payload_case[index] = 1")])
  n := n + (← checkRoute "Build import qualification" (← IO.FS.readFile (src / "application/project_build/build_sources.omg"))
    ["!|qualifiers|::product_only(@roots.qualifiers, roots.imports[i], generation) &&
       !|authored|::request(source, source_id, generation, roots.imports[i].root, @roots.members[begin..end], i, imports) ->
       false, _ -> page_imports(source, roots, source_id, generation, imports, i + 1)"]
    [("generation) && !|authored|::request","generation) || !|authored|::request"),
     ("@roots.members[begin..end]","@roots.members[..]")])
  n := n + (← checkRoute "inspection goals" (← IO.FS.readFile (psi / "codec/inspection/inspection_records.omg"))
    ["sites.ambiguous || sites.matched != layout.seal_count -> false, layout.seal_count == 0 -> true,",
     "start > artifact.length || len > artifact.length - start || size > goals.length -> false,",
     "verify(@artifact[start..start + len], @goals[..size], @mutable expected, 0)",
     "link.site.operation == 0 -> verify(section, links, expected, index + 1),
       !|integer|::encode_goal(expected, link.site) -> false,",
     "offset > section.length || n > section.length - offset || n > expected.bytes.length -> false,
       !same(@section[offset..offset + n], @expected.bytes[..n], 0) -> false,
       _ -> verify(section, links, expected, index + 1)"]
    [("sites.ambiguous ||","false ||"),("sites.matched != layout.seal_count","false"),
     ("size > goals.length","false"),("@goals[..size]","@goals[..0]"),
     ("link.site.operation == 0","true"),("!|integer|::encode_goal(expected, link.site)","false"),
     ("n > section.length - offset","false"),("@expected.bytes[..n]","@section[offset..offset + n]")])
  n := n + (← checkRoute "inspection caller" (← IO.FS.readFile (psi / "codec/inspection/module_inspection.omg"))
    ["mutable goals: [|evidence|::GoalLink; 8192];
       match |records|::read_with_declarations(bytes, limits, identities, declaration_scratch, metadata, @mutable goals[..]) {",
     "close_module( bytes, @bytes[start..start + len], @mutable goals[..], layout, charged.account,",
     "sites.exhausted -> ModuleInspection::RecordRefusal { reason: |records|::InspectionRecords::ResourceLimit },
       !|records|::valid_goals(artifact, layout, @sites, goals, size) ->
       ModuleInspection::RecordRefusal { reason: |records|::InspectionRecords::InvalidEvidence },"]
    [("@mutable goals[..]","@mutable goals[..0]"),("sites.exhausted ->","false ->"),
     ("!|records|::valid_goals(artifact, layout, @sites, goals, size)","false")])
  n := n + (← checkRoute "module operands" (← IO.FS.readFile (psi / "wire/codecs/sections/structure/module_catalog.omg"))
    ["|machine_body|::decode_body_with_sites(reader, bytes, @mutable out_machines[machine_index].body, keys, sites, goals, values)",
     "let status: u8 = |machine_body|::read_values(@mutable parameters, bytes, sites, values); let limit: u64 = goals.length;
       match { status != |codec|::CODEC_OK || parameters.offset != out_machines[machine_index].contract.parameter_order_start -> {
       sites.ambiguous = true; }, _ -> |evidence|::bind_operands(@values[..], sites, goals, limit)"]
    [("keys, sites, goals, values","keys, sites, other, values"),("sites.ambiguous = true;","sites.ambiguous = false;"),
     ("@values[..], sites, goals, limit","@values[..], sites, goals, 0")])
  n := n + (← checkRoute "unsupported target" (← IO.FS.readFile (code /
    "representations/target-operations/target-vocabulary/src/calling/boundary/realizations.rs"))
    ["match (target.architecture, self.x86_scalar_fma) { (target::Architecture::Alpha, _) => false,",
     "match target.native_target().architecture { target::Architecture::Alpha => None,"]
    [("Alpha, _) => false","Alpha, _) => true"),("Alpha => None","Alpha => Some(other)")])
  n := n + (← checkRoute "interrupt settlement" (← IO.FS.readFile (code / "verification/provider-admission/admit_providers.rs"))
    ["let expected = native_intrinsics::CompilerIntrinsicExecutionIdentity::StaticInterrupt(operation);
       mechanisms .binary_search_by_key(&boundary, |row| row.boundary)
       .is_ok_and(|position| mechanisms[position].mechanism == expected.into())",
     "request.engine == crate::ExecutionEngine::Native && boundary == settlement.boundary && module
       .boundary_machine(boundary) .and_then(|decl| decl.declaration.as_ref())
       .and_then(|call| call.execution.static_interrupt_operation()) == Some(operation)
       && admitted_interrupt(&interrupt_mechanisms, boundary, operation)",
     "return (!admitted_interrupt(interrupt_mechanisms, *boundary, kind)).then(|| {"]
    [("mechanisms[position].mechanism == expected.into()","true"),
     ("request.engine == crate::ExecutionEngine::Native","true"),("boundary == settlement.boundary","true"),
     ("== Some(operation)","!= Some(operation)"),("!admitted_interrupt(interrupt_mechanisms, *boundary, kind)","false")])
  IO.println s!"Checked host scope, evidence and target restrictions. Refused {n} changes."

def main (args : List String) : IO Unit := do
  if let ["--receiver", path] := args then return ← receiverRoutes (System.FilePath.mk path)
  let hosted := args.head? == some "--hosted"
  let [path] := (if hosted then args.drop 1 else args) | throw (IO.userError "Expected an Omega checkout")
  let clauses := if hosted then Reopen.clauses.map (·.replace "@summary, @tables" "@summary, @scratch.tables") else Reopen.clauses
  let omega := System.FilePath.mk path
  let root := omega / "source/subsystems/compiler"
  let compiler := omega / "source-rust/subsystems/compiler"
  let checked ← IO.FS.readFile (compiler / "source-to-psi/representations/checked-program/checked_program.rs")
  let output ← IO.FS.readFile (compiler / "build/publication/output.rs")
  unless rust checked output do throw (IO.userError "Changed Rust publication gate")
  let codec ← IO.FS.readFile (root / "psi/artifact/codec/inspection/module_psi_report.omg")
  let stage ← IO.FS.readFile (root / "source-to-psi/pipeline/03_check/07_checked-program-to-psi/publish_canonical_psiart.omg")
  let front ← IO.FS.readFile (root / "source-to-psi/source_to_psi_envelope.omg")
  unless policy hosted codec == some clauses do throw (IO.userError "Changed local synchronization policy")
  unless caller hosted stage do throw (IO.userError "Changed local publication decision")
  unless envelope front do throw (IO.userError "Changed application or source publication")
  hostChanges hosted omega
  selfRoutes hosted omega front stage
  providerRoutes omega
  let changes := [
    (0, "counts.provider_candidate_count == 0", "true"),
    (0, "summary.sections.has_publication", "true"),
    (0, "len > bytes.length - start", "false"),
    (0, "selected != entry", "false"),
    (0, "summary.counts.machine_count != machines", "false"),
    (0, "psi_identity_eq(@identity, expected)", "psi_identity_eq(@identity, @identity)"),
    (0, "!synchronization_free(@bytes[start..start + len], @summary, @tables)", "false"),
    (0, "stats.obligations == expected_calls", "true"), (0,"stats.has_slots == (expected_calls != 0)","true"),
    (0, "matches_sync_obligation_count(semantic, summary, tables, 0)", "true"),
    (0, "stats.rows > 0u64","true"), (0,"!uninstalled_declarations(@summary.counts)","false"),
    (0, "machines, 0, 0)", "machines, 1, 0)"),
    (0, "summary.counts.service_count != services", "false"),
    (0, "summary.counts.boundary_machine_count != requirements", "false"),
    (0, "services != 0 || requirements != 0", "false"),
    (0, "scope, start, len, work, false)", "scope, start, len, work, true)"),
    (0, "closed_local(identity, scope, start, len)", "closed_local(identity, scope, 0, len)"),
    (1, "workspace.input.service_count,", "0,"),
    (1, "workspace.input.boundary_machine_count", "0"),
    (1, "!|boundary_calls|::publish_reach(", "!other("),
    (1, "custody, entry, |typed_table|::TYPE_NONE", "custody, 1, |typed_table|::TYPE_NONE"),
    (1, "@output[..published.written]", "@output[..]"),
    (1, "written: published.written,", "written: output.length,"),
    (1, "closed_module: module", "closed_module: empty_closed_module_meta()"),
    (2, "published.result.entry_machine_id != (machine_id as u64)", "false"),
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
    let x := if hosted && i == 0 then x.replace "@summary, @tables" "@summary, @scratch.tables" else x
    let passed := match i with
      | 0 => policy hosted (codec.replace x y) == some clauses
      | 1 => caller hosted (stage.replace x y)
      | 2 => envelope (front.replace x y)
      | 3 => rust (checked.replace x y) output
      | _ => rust checked (output.replace x y)
    if passed then throw (IO.userError s!"Accepted publication change at {x}")
  IO.println s!"Parsed local publication policy and refused {changes.length} publication changes."
