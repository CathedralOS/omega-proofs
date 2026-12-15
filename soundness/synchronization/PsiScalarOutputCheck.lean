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

private def reviewed (wire body reader bridge : String) : Bool :=
  tags body == some ((List.range 256).filter fun k => decide (allowed k)) &&
  ordered wire ["public const OP_TRAPPING_INTEGER: u8 = 91u8;",
    "public const TRAPPING_SHIFT_LEFT: u8 = 6u8;", "public const TRAPPING_SHIFT_RIGHT: u8 = 7u8;"] &&
  ordered body ["public machine direct_call(", "kind == SCALAR_CALL || kind == UNIT_CALL",
    "machine read_operations(",
    "body.has_trapping_shift = body.has_trapping_shift || op.kind == |structural|::OP_TRAPPING_INTEGER;",
    "read_operations(bytes, pos, rows, sites, block_id, body, arguments, count, op_index + 1)",
    "transition primitive.ok && is_trapping_shift(op)", "machine read_blocks(",
    "read_operations(bytes, pos, ops, sites, row.id, body, arguments, end, start);",
    "machine published_writes(",
    "body.has_empty_write_frame = tag.ok && tag.value == 1 && count_is(bytes, pos, 0);",
    "!published_writes(bytes, pos, body) -> false,",
    "public machine supports_scalar_output(",
    ") -> bool {\n    body.ok && body.has_empty_write_frame && !body.has_trapping_shift\n}",
    "public machine read_for_linking(", "has_trapping_shift: false,", "has_empty_write_frame: false,",
    "!read_blocks(bytes, @mutable pos, operations, sites, arguments, table, @mutable body) -> body,",
    "!signature(bytes, @mutable pos,", "body.ok = true;"] &&
  ordered reader ["public machine read_with_arguments(",
    "read_program(bytes, limits, \"\", parameters, operations, arguments)",
    "public machine read_program(", "!|scope|::bind_graph(",
    "!|report|::synchronization_free(bytes, @decoded, @tables) -> Inspection::UnsupportedShape,",
    "!bodies(bytes, @graph,", "!call_rows(@graph,", "|| !linked(@graph,",
    "_ -> Inspection::Program { summary: move summary }", "machine bodies(",
    "machine_index == graph.count -> true,\n        machine_index >= graph.rows.length || machine_index >= summary.machines.length || first_parameter > pc", "let body: |scalar|::ScalarBodyResult = checked_body(",
    "!|scalar|::supports_scalar_output(@body) || body.next_offset != machine_row.decl.machine_end",
    "summary.machines[machine_index] = MachineSummary {", "bodies(\n", "machine_index + 1,",
    "machine checked_body(", "|scalar|::read_for_linking(", "machine check_calls(",
    "caller_ops[operation_index].kind >= |scalar|::INTEGER_CONSTANT && caller_ops[operation_index].kind <= |scalar|::INTEGER_WIDEN ->",
    "!|scalar|::direct_call(caller_ops[operation_index].kind) -> false,"] &&
  ordered bridge ["public machine compile_psiart_v4_via_canonical_native_pipeline_with_limits(",
    "match |scalar_inspection|::read_with_arguments(\n                    artifact_bytes,\n                    load_limits,",
    "|scalar_inspection|::Inspection::Program { summary } ->", "translate_machines(",
    "|driver|::run_canonical_native_pipeline(", "res.program_fingerprint = summary.identity.program_fingerprint;",
    "_ -> failed_bridge(BRIDGE_ERR_INVALID_PSIART, 0u64, selected_profile)",
    "public machine compile_psiart_v4_via_canonical_native_pipeline(",
    "compile_psiart_v4_via_canonical_native_pipeline_with_limits(\n        artifact_bytes,",
    "|closed_module|::default_load_limits(),"]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected the self-host compiler directory")
  let root := System.FilePath.mk path
  let wire ← IO.FS.readFile (root / "psi/artifact/wire/structural_operation_encode.omg")
  let body ← IO.FS.readFile (root / "psi/artifact/wire/scalar_machine_body.omg")
  let reader ← IO.FS.readFile (root / "psi/artifact/codec/scalar_inspection.omg")
  let bridge ← IO.FS.readFile (root / "psi-to-native/driver/canonical_native_pipeline/psiart_to_canonical_native.omg")
  let check (rows : List String) := match rows with
    | [w,b,r,c] => reviewed w b r c
    | _ => false
  let sources := [wire,body,reader,bridge]
  unless check sources do throw (IO.userError "Changed saved scalar admission policy")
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
    (3,"match |scalar_inspection|::read_with_arguments(","match unchecked("),
    (3,"res.program_fingerprint = summary.identity.program_fingerprint;","res.program_fingerprint = 0;")]
  for (i,old,new) in changes do
    let src := sources[i]!
    if (src.splitOn old).length != 2 || check (sources.set i (src.replace old new)) then
      throw (IO.userError s!"Review scalar control {old}")
  IO.println s!"Checked saved scalar output guards and refused {changes.length} substitutions."
