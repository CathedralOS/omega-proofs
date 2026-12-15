import PsiScalarOutput

open Omega.Synchronization.Compiler.ScalarOutput

-- Source review of the pinned decision points. This is a change detector.
-- Decoder correctness and implementation correspondence remain assumptions.
private def ordered (text : String) : List String → Bool
  | [] => true
  | part :: rest =>
    match text.splitOn part with
    | [_, tail] => ordered tail rest
    | _ => false

private def tags (body : String) : Option (List Nat) := do
  let [_, start] := body.splitOn "public const INTEGER_CONSTANT:" | none
  let [rows, _] := start.splitOn "const UNIT_RESULT:" | none
  (("public const INTEGER_CONSTANT:" ++ rows).trimAscii.toString.splitOn "\n").mapM fun row => do
    let [name, rhs] := row.splitOn ": u8 = " | none
    guard (name.startsWith "public const " && rhs.endsWith ";")
    (rhs.dropEnd 1).toString.toNat?

private def wirePolicy (wire : String) : Bool :=
  ordered wire ["public const OP_TRAPPING_INTEGER: u8 = 91u8;",
    "public const TRAPPING_SHIFT_LEFT: u8 = 6u8;", "public const TRAPPING_SHIFT_RIGHT: u8 = 7u8;"]

private def bodyPolicy (body : String) : Bool :=
  tags body == some ((List.range 256).filter fun k => decide (allowed k)) &&
  ordered body ["public machine direct_call(", "kind == SCALAR_CALL || kind == UNIT_CALL",
    "machine read_operations(",
    "body.has_trapping_shift = body.has_trapping_shift || op.kind == |structural|::OP_TRAPPING_INTEGER;",
    "read_operations(bytes, pos, rows, sites, block_id, body, arguments, count, op_index + 1)",
    "transition primitive.ok && is_trapping_shift(op)", "machine read_blocks(",
    "read_operations(bytes, pos, ops, sites, row.id, body, arguments, end, start);",
    "machine published_writes(",
    "body.has_empty_write_frame = tag.ok && tag.value == 1 && count_is(bytes, pos, 0);",
    "!published_writes(bytes, pos, body) -> false,",
    "public machine is_trapping_shift(",
    "operation.kind == |structural|::OP_TRAPPING_INTEGER && (operation.constant == (|structural|::TRAPPING_SHIFT_LEFT as u64) || operation.constant == (|structural|::TRAPPING_SHIFT_RIGHT as u64))",
    "public machine supports_scalar_output(",
    ") -> bool {\n    body.ok && body.has_empty_write_frame && !body.has_trapping_shift\n}",
    "public machine read_for_linking(", "has_trapping_shift: false,", "has_empty_write_frame: false,",
    "!read_blocks(bytes, @mutable pos, operations, sites, arguments, table, @mutable body) -> body,",
    "!signature(bytes, @mutable pos,", "body.ok = true;"]

private def readerPolicy (reader : String) : Bool :=
  ordered reader ["public machine read_with_arguments(",
    "read_program(bytes, limits, \"\", parameters, operations, arguments)",
    "public machine read_program(",
    "inspect_program(bytes, limits, target, parameters, operations, arguments, false)",
    "public machine read_for_native_admission(",
    "inspect_program(bytes, limits, target, parameters, operations, arguments, true)",
    "machine inspect_program(", "close_scalar(\n                                @bytes[start..start + len],",
    "arguments,\n                                native_admission\n                            )", "machine close_scalar(",
    "let selected: bool = target.length > 0 && module.counts.program_entry_contract_count > 0;",
    "true -> |contracts|::entry_for_target(bytes, @tables.program_entry_contracts[..], module.counts.program_entry_contract_count, target),",
    "selected && (root == 0 || !matches_entry(layout.entry, root)) -> Inspection::UnsupportedShape,",
    "!selected && layout.seal_count != 0 -> Inspection::UnsupportedShape,",
    "!|scope|::bind_graph(bytes, layout.next_semantic_table, identities, @mutable types[..], @tables, @module.counts, root, @ids[count..count + size], @mutable graph)",
    "let decoded: |mod_insp|::ModuleSummary", "counts: module.counts,",
    "summary.identity = layout.semantic_identity;", "summary.entry = layout.entry;",
    "summary.count = graph.count;",
    "!|report|::synchronization_free(bytes, @decoded, @tables) -> Inspection::UnsupportedShape,",
    "!bodies(bytes, native_admission, @graph,", "!call_rows(@graph,", "|| !linked(@graph,",
    "_ -> Inspection::Program { summary: move summary }",
    "program.machines[machine_index].body.has_trapping_shift -> 513,", "machine bodies(",
    "machine_index == graph.count -> true,\n        machine_index >= graph.rows.length || machine_index >= summary.machines.length || first_parameter > pc", "let body: |scalar|::ScalarBodyResult = checked_body(",
    "!body.ok || body.next_offset != machine_row.decl.machine_end",
    "!|scalar|::supports_scalar_output(@body) && !(native_admission && body.has_trapping_shift && !body.has_empty_write_frame && (body.crash_mask & |scalar|::CRASH_MASK_TRAP) != 0) ->",
    "body.tail_count != 0 && !machine_row.owns_obligations -> false,",
    "machine_row.owns_obligations && body.tail_count == 0 && !body.has_crash_exit && !body.has_trapping_shift -> false,",
    "summary.machines[machine_index] = MachineSummary {", "bodies(\n", "native_admission,", "machine_index + 1,",
    "machine checked_body(", "|scalar|::read_for_linking(", "machine check_calls(",
    "(caller_ops[operation_index].kind >= |scalar|::INTEGER_CONSTANT && caller_ops[operation_index].kind <= |scalar|::INTEGER_WIDEN) || (caller.body.has_trapping_shift && |scalar|::is_trapping_shift(@caller_ops[operation_index])) ->",
    "!|scalar|::direct_call(caller_ops[operation_index].kind) -> false,"]

private def graphPolicy (graph : String) : Bool :=
  ordered graph ["public machine bind_graph(", "let count: u64 = counts.machine_count;",
    "graph.count != count || p.offset != tables.proof_scope_end -> false,",
    "root != 0 && !select_closure(graph, root, evidence) -> false,",
    "_ -> bind_machines(bytes, tables, graph, 0)", "machine enqueue(",
    "id == 0 || id > count || id > selection.seen.length -> false,",
    "selection.seen[id - 1] = true;", "machine visit(",
    "row.entry_requires || row.decl.machine != slot + 1",
    "!enqueue(selection, graph.sites[site].callee, graph.count) -> false,",
    "public machine select_closure(", "!enqueue(@mutable selection, root, graph.count) -> false,",
    "!visit(@mutable selection, graph, 0) || !seals_outside(@selection, evidence, 0) -> false,",
    "compact(graph, @selection, 0, 0, 0);", "graph.count == selection.count",
    "owner > 0 && selection.seen[owner - 1] -> false,", "machine compact(",
    "!selection.seen[index] -> compact(graph, selection, index + 1, used, owners),",
    "let row: GraphMachine = graph.rows[index];\n                graph.rows[used] = row;",
    "machine associations(", "transition id.ok && id.value == row_index + 1",
    "machine bind_machines(", "row.decl.machine != tables.machines[slot].body.machine_id"]

private def reportPolicy (report : String) : Bool := Id.run do
  let [_, tail] := report.splitOn "machine scan_machines_sync(" | return false
  let [sectionBody, _] := tail.splitOn "machine write_sync_layout_machines(" | return false
  return ordered sectionBody ["transition idx == machines.length || !state.out_ok",
    "|machine_body|::scan_machine_body_sync(semantic, row.body.start, row.body.blocks_end, local_catalog, mode, state, out);",
    "match sync_machine_has_trailing_row(@row.contract) {\n                        true -> |machine_body|::sync_observe_row(state, out, mode, 121u8),",
    "scan_machines_sync(semantic, machines, local_catalog, mode, state, out, idx + 1u64)",
    "public machine synchronization_free(", "let count: u64 = summary.counts.machine_count;",
    "count == 0u64 || count > tables.machines.length -> false,",
    "let machines: @[|catalog|::MachineEntryRow] = @tables.machines[..count];",
    "observe_global_sync_rows(summary, machines, @mutable stats, @mutable unused[..0u64], |machine_body|::SYNC_SCAN_STATS);",
    "scan_machines_sync(semantic, machines, false, |machine_body|::SYNC_SCAN_STATS, @mutable stats, @mutable unused[..0u64], 0u64);",
    "stats.out_ok && stats.rows > 0u64 && stats.obligations == 0u64 && !stats.has_slots"]

private def bridgePolicy (bridge : String) : Bool :=
  ordered bridge ["|scalar_body|::is_trapping_shift(@op) -> {",
    "left_raw.found && right_raw.found && is_supported_fixed_int(left_raw.scalar_type) && is_supported_fixed_int(right_raw.scalar_type)",
    "let primitive: u8 = match op.constant == (|structural|::TRAPPING_SHIFT_LEFT as u64)",
    "true -> |abstract_ir|::TRAPPING_SHIFT_LEFT,", "false -> |abstract_ir|::TRAPPING_SHIFT_RIGHT",
    "operation_kind: |abstract_ir|::ADMIT_OP_TRAPPING_INTEGER,",
    "psi_operation: op.id,", "primitive: primitive,", "value_bits: left_raw.scalar_type.width,",
    "count_bits: right_raw.scalar_type.width,", "count_signed: right_raw.scalar_type.signed",
    "public machine compile_psiart_v4_via_canonical_native_pipeline_with_limits(",
    "match |scalar_inspection|::read_for_native_admission(\n                    artifact_bytes,\n                    load_limits,",
    "|target_profile_mod|::profile_target_name(selected_profile),",
    "|scalar_inspection|::Inspection::Program { summary } ->",
    "let m_idx: u64 = find_machine_index(@summary, id);", "let machine_count: u64 = summary.count;",
    "let translated: BlockTranslationStatus = translate_machines(",
    "transition !translated.ok", "workspace.input_program.entry_machine_id = id;",
    "workspace.input_program.function_count = machine_count;",
    "|driver|::run_canonical_native_pipeline(", "res.program_fingerprint = summary.identity.program_fingerprint;",
    "_ -> failed_bridge(BRIDGE_ERR_INVALID_PSIART, 0u64, selected_profile)",
    "public machine compile_psiart_v4_via_canonical_native_pipeline(",
    "compile_psiart_v4_via_canonical_native_pipeline_with_limits(\n        artifact_bytes,",
    "|closed_module|::default_load_limits(),"]

-- The public saved-program route must send the inspected slice through the
-- same target-aware bridge. Inspection alone yields no executable.
private def facadePolicy (source : String) : Bool :=
  ordered source [
    "public machine compile_saved_psi_program(",
    "let admission: SavedPsiAdmissionSummary = inspect_and_admit_saved_psi( artifact_bytes, request.load_limits, request.contained_only, !require_native_executable, @mutable workspace.inspection );",
    "transition !admission.ok { true -> failed_canonical_compile(",
    "false -> match request.request_kind == COMPILE_REQUEST_NATIVE {",
    "image_byte_length: 0u64, program_fingerprint: admission.closed_module.identity.program_fingerprint,",
    "true -> { let compiled: |canonical_native|::CanonicalNativeResult = |psiart_bridge|::compile_psiart_v4_via_canonical_native_pipeline_with_limits( artifact_bytes, request.load_limits, request.selected_target_profile, @mutable workspace.native_workspace, image_output );",
    "transition !compiled.admitted || compiled.failed_stage != |canonical_native|::STAGE_NONE { true -> failed_canonical_compile(",
    "false -> { let fingerprint_matches: bool = |psi_closed|::digest32_eq( @compiled.program_fingerprint, @admission.closed_module.identity.program_fingerprint );",
    "transition !fingerprint_matches { true -> failed_canonical_compile(",
    "orchestration_error(COMPILER_ERROR_FINGERPRINT_MISMATCH)",
    "false -> { let complete_outcome: |outcome|::CompilerRequestOutcome = |outcome|::outcome_complete(); CanonicalCompileResult { ok: true,",
    "selected_target_profile: compiled.target_profile,", "entry_machine_id: compiled.entry_machine_id,",
    "program_fingerprint: compiled.program_fingerprint,"]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected the self-host compiler directory")
  let root := System.FilePath.mk path
  let wire ← IO.FS.readFile (root / "psi/artifact/wire/structural_operation_encode.omg")
  let body ← IO.FS.readFile (root / "psi/artifact/wire/scalar_machine_body.omg")
  let reader ← IO.FS.readFile (root / "psi/artifact/codec/scalar_inspection.omg")
  let bridge ← IO.FS.readFile (root / "psi-to-native/driver/canonical_native_pipeline/psiart_to_canonical_native.omg")
  let graph ← IO.FS.readFile (root / "psi/artifact/wire/scalar_module_declarations.omg")
  let report ← IO.FS.readFile (root / "psi/artifact/codec/module_psi_report.omg")
  let raw ← IO.FS.readFile (root / "facade/compiler.omg")
  let facade := String.intercalate " " (((raw.splitOn "\n").map fun l => l.trimAscii.toString).filter (· != ""))
  let checks := [(wire, wirePolicy), (body, bodyPolicy), (reader, readerPolicy),
    (bridge, bridgePolicy), (graph, graphPolicy), (report, reportPolicy), (facade, facadePolicy)]
  for (source, check) in checks do
    unless check source do throw (IO.userError "Changed saved scalar admission policy")
  let changes := [
    (0,"= 91u8;","= 90u8;"), (1,"INTEGER_WIDEN: u8 = 20;","INTEGER_WIDEN: u8 = 21;"),
    (1,"body.has_trapping_shift || op.kind","op.kind"),
    (1,"tag.ok && tag.value == 1 && count_is(bytes, pos, 0)","tag.ok"),
    (1,"!published_writes(bytes, pos, body)","false"),
    (1,"body.ok && body.has_empty_write_frame && !body.has_trapping_shift","body.ok"),
    (2,"!|report|::synchronization_free(bytes, @decoded, @tables)","false"),
    (2,"!|scalar|::supports_scalar_output(@body)","!body.ok"),
    (2,"machine_index == graph.count -> true,\n        machine_index >= graph.rows.length || machine_index >= summary.machines.length || first_parameter > pc","machine_index == 1 -> true,"),
    (2,"!|scalar|::direct_call(caller_ops[operation_index].kind)","false"),
    (3,"load_limits,","|closed_module|::default_load_limits(),"),
    (3,"match |scalar_inspection|::read_for_native_admission(","match unchecked("),
    (2,"operations, arguments, false)","operations, arguments, true)"),
    (2,"operations, arguments, true)","operations, arguments, false)"),
    (2,"!bodies(bytes, native_admission,","!bodies(bytes, true,"),
    (2,"native_admission && body.has_trapping_shift","body.has_trapping_shift"),
    (2,"!body.has_empty_write_frame && (body.crash_mask","(body.crash_mask"),
    (2,"(body.crash_mask & |scalar|::CRASH_MASK_TRAP) != 0","true"),
    (2,"program.machines[machine_index].body.has_trapping_shift -> 513,",""),
    (2,"caller.body.has_trapping_shift && |scalar|::is_trapping_shift(@caller_ops[operation_index])","true"),
    (3,"psi_operation: op.id,","psi_operation: 0,"),
    (3,"count_bits: right_raw.scalar_type.width,","count_bits: left_raw.scalar_type.width,"),
    (3,"count_signed: right_raw.scalar_type.signed","count_signed: false"),
    (3,"false -> |abstract_ir|::TRAPPING_SHIFT_RIGHT","false -> |abstract_ir|::TRAPPING_SHIFT_LEFT"),
    (3,"res.program_fingerprint = summary.identity.program_fingerprint;","res.program_fingerprint = 0;"),
    (2,"selected && (root == 0 || !matches_entry(layout.entry, root))","false"),
    (2,"counts: module.counts,","counts: selected.counts,"),
    (3,"|target_profile_mod|::profile_target_name(selected_profile),","empty_name,"),
    (2,"summary.entry = layout.entry;","summary.entry = selected.entry;"),
    (3,"workspace.input_program.entry_machine_id = id;","workspace.input_program.entry_machine_id = 1;"),
    (3,"let machine_count: u64 = summary.count;","let machine_count: u64 = 1;"),
    (4,"graph.count != count || p.offset != tables.proof_scope_end","false"),
    (4,"root != 0 && !select_closure(graph, root, evidence)","false"),
    (4,"!enqueue(selection, graph.sites[site].callee, graph.count)","false"),
    (4,"!seals_outside(@selection, evidence, 0)","false"),
    (4,"graph.rows[used] = row;","graph.rows[used] = graph.rows[used];"),
    (4,"transition id.ok && id.value == row_index + 1","transition id.ok"),
    (5,"transition idx == machines.length || !state.out_ok","transition idx == 1"),
    (5,"@tables.machines[..count];","@tables.machines[..1];"),
    (5,"scan_machines_sync(semantic, machines, false,","scan_machines_sync(semantic, machines, true,"),
    (5,"observe_global_sync_rows(summary, machines, @mutable stats, @mutable unused[..0u64],","skip_globals("),
    (5,"stats.obligations == 0u64 && !stats.has_slots","true"),
    (6,"transition !admission.ok {","transition false {"),
    (6,"compile_psiart_v4_via_canonical_native_pipeline_with_limits( artifact_bytes,","compile_psiart_v4_via_canonical_native_pipeline_with_limits( replacement,"),
    (6,"request.load_limits, request.selected_target_profile, @mutable workspace.native_workspace,","defaults, request.selected_target_profile, @mutable workspace.native_workspace,"),
    (6,"request.selected_target_profile, @mutable workspace.native_workspace,","other, @mutable workspace.native_workspace,"),
    (6,"!compiled.admitted || compiled.failed_stage","compiled.failed_stage"),
    (6,"compiled.failed_stage != |canonical_native|::STAGE_NONE","false"),
    (6,"@compiled.program_fingerprint,","@admission.closed_module.identity.program_fingerprint,"),
    (6,"transition !fingerprint_matches {","transition false {"),
    (6,"entry_machine_id: compiled.entry_machine_id,","entry_machine_id: 1,"),
    (6,"program_fingerprint: compiled.program_fingerprint,","program_fingerprint: stale,")]
  for (i,old,new) in changes do
    let some (src, check) := checks[i]? | throw (IO.userError "Unknown scalar control")
    if (src.splitOn old).length != 2 || check (src.replace old new) then
      throw (IO.userError s!"Review scalar control {old}")
  IO.println s!"Checked saved scalar output guards and refused {changes.length} substitutions."
