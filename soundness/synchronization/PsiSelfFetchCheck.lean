import PsiSelfFetch

open Omega.Synchronization.Compiler.SelfFetch

-- This checks the reviewed source projection, not the Omega compiler or
-- its machine code. Demand the exact positive lists, the complementary
-- non-neutral wire arms and the actual charge/advance/dispatch order.
private def condition (group : List Nat) : String :=
  if group == List.range' 1 32 then "tag >= 1u8 && tag <= 32u8"
  else if group == List.range' 112 7 then "tag >= 112u8 && tag <= 118u8"
  else String.intercalate " || " (group.map fun t => s!"tag == {t}u8")

private def signature (name : String) :=
  "machine " ++ name ++ "(\n    tag: u8\n) -> bool {\n    "

private def positive :=
  signature "direct_operation" ++ condition direct ++ "\n}\n\n" ++
  signature "local_operation" ++ "transition {\n" ++
  String.join (ordinary.map fun group => "        " ++ condition group ++ " -> true,\n") ++
  "        _ -> false\n    }\n}\n\n" ++
  signature "local_terminator" ++ condition exits ++ "\n}"

private def wireTags (wire : String) : Option (List Nat) := do
  let [_, rest] := wire.splitOn "machine sync_observe_operation(" | none
  let [body, _] := rest.splitOn "machine sync_scan_cleanup_actions_for_layout(" | none
  let arms := (body.splitOn "\n").filter fun line => line.startsWith "                op_tag == "
  let tags ← arms.mapM fun line => do
    let [tests, ""] := line.trimAscii.toString.splitOn " -> {" | none
    (tests.splitOn " || ").mapM fun test => do
      let ["", n] := test.splitOn "op_tag == " | none
      let some value := (n.dropEnd 2).toString.toNat? | none
      guard (n == toString value ++ "u8")
      return value
  let first :: more := tags | none
  guard (first == direct)
  return more.flatten

private def once (text part : String) : Bool := (text.splitOn part).length == 2

private def ordered (text : String) : List String → Bool
  | [] => true
  | needle :: rest =>
    match text.splitOn needle with
    | [_, after] => ordered after rest
    | _ => false

private def segment (text first last : String) : Option String := do
  let [_, rest] := text.splitOn first | none
  let [body, _] := rest.splitOn last | none
  return body

private def guards (engine wire : String) : Option Unit := do
  guard (once engine positive && (← wireTags wire) == effects)
  guard (once engine "site.crossing = trailer.present;")
  guard (once engine "let site: OperationSite = read_operation(reader, semantic);")
  guard (once engine "read_terminator(reader, semantic, machines).status != |codec|::CODEC_OK -> INIT_ERR_MALFORMED")
  guard (once engine "expected.value != ocnt.value" && once engine "|| indexed.offset != r.offset")
  let enter ← segment engine "machine enter_block(" "machine push_call_frame("
  guard (ordered enter ["|st|::find_block_offset(vm, midx, target_block_id)", "transition off_res.found",
    "offset: off_res.offset", "let bid: |wire|::ReadU64Result = |wire|::read_id(@mutable r, semantic)",
    "mutable indexed: |wire|::WireReader = |wire|::WireReader { offset: r.offset }",
    "bid.status == |codec|::CODEC_OK && bid.value == target_block_id",
    "let ocnt: |wire|::ReadU32Result = |wire|::read_u32(@mutable r, semantic)",
    "read_block_count(@mutable indexed, semantic, is_entry)",
    "ocnt.status != |codec|::CODEC_OK || expected.status != |codec|::CODEC_OK || expected.value != ocnt.value",
    "|| indexed.offset != r.offset", "true -> false,", "false -> {",
    "vm.frames[fidx].block_id = target_block_id;", "vm.frames[fidx].block_offset = off_res.offset;",
    "vm.frames[fidx].op_offset = r.offset;", "vm.frames[fidx].ops_remaining = ocnt.value as u64;"])
  guard (once engine "!|report|::synchronization_free(semantic, selected, tables) -> RunEvent::SynchronizationRefused")
  guard (once engine "machine exec_atomic_access_op(" && once engine "exec_atomic_access_op(")
  guard (once engine "machine exec_boundary_call_op(" && once engine "exec_boundary_call_op(")
  guard ((engine.splitOn "exec_op_payload(").length == 3)
  guard ((engine.splitOn ".op_offset = ").length == 3)
  guard ((engine.splitOn ".ops_remaining = ").length == 3)
  guard (once engine "let callee_id: |wire|::ReadU64Result = |wire|::read_id(r, semantic);")
  guard (once engine "push_call_frame(semantic, @tables.machines[..mcount], vm, callee_id.value,")
  guard ((engine.splitOn "exec_call_op(").length == direct.length + 2)
  guard (direct.all fun t => once engine ("\n        " ++ toString t ++ "u8 -> exec_call_op(r, semantic,"))
  let policy ← segment engine "machine admitted_operation(" "machine read_no_normal_callee("
  guard (ordered policy ["site.status != |codec|::CODEC_OK || site.crossing -> false,",
    "direct_operation(site.tag) -> {", "offset: site.payload", "|wire|::read_id(@mutable call, semantic)",
    "callee.status == |codec|::CODEC_OK && call.offset <= site.trailer_offset && |st|::find_machine_index(machines, callee.value).found",
    "_ -> local_operation(site.tag)"])
  let op ← segment engine "machine exec_one_op(" "machine exec_op_payload("
  guard (ordered op ["@tables.machines[..count]", "offset: frame.op_offset",
    "read_operation(@mutable r, semantic)", "frame.ops_remaining == 0u64 -> yield_op(",
    "site.status != |codec|::CODEC_OK -> yield_op(",
    "!frame_contains(frame, machines, vm, r.offset) -> yield_op(",
    "!admitted_operation(site, semantic, machines) -> yield_op(RunEvent::SynchronizationRefused)",
    "meter_charge_operation(@mutable vm.work, site.id, site.tag)", "true -> charged,",
    "vm.frames[fidx].op_offset = r.offset;", "vm.frames[fidx].ops_remaining = frame.ops_remaining - 1u64;",
    "r.offset = site.payload;", "exec_op_payload(", "site.tag,", "site.has_scalar,"])
  let exit ← segment engine "machine index_no_normal_call(" "machine skip_ops_for_index("
  guard (ordered exit ["read_no_normal_callee(reader, semantic)",
    "!|st|::find_machine_index(machines, callee.value).found -> |codec|::CODEC_ERR_MALFORMED_STRUCTURAL",
    "transfers.value != 0u32 -> |codec|::CODEC_ERR_MALFORMED_STRUCTURAL",
    "kind.value == 19u8 -> index_no_normal_call(reader, semantic, machines)",
    "local_terminator(kind.value) -> |machine_body|::skip_terminator_payload_pub(reader, semantic, kind.value)",
    "_ -> |codec|::CODEC_ERR_INVALID_TAG", "assembly.status == |codec|::CODEC_OK && !assembly.value",
    "true -> kind,"])
  let term ← segment engine "machine exec_terminator(" "public machine execute_compilation("
  guard (ordered term ["@tables.machines[..count]", "offset: frame.op_offset",
    "read_terminator(@mutable r, semantic, machines)", "frame.ops_remaining != 0u64 -> yield_op(",
    "ttag.status != |codec|::CODEC_OK -> yield_op(RunEvent::SynchronizationRefused)",
    "!frame_contains(frame, machines, vm, r.offset) -> yield_op(",
    "r.offset = frame.op_offset + 1u64;", "charge_exit(semantic, r.offset, ttag.value, vm)",
    "true -> charged,", "match ttag.value {", "19u8 -> {", "read_no_normal_callee(@mutable r, semantic)"])

def main (args : List String) : IO Unit := do
  let [engine, wire] := args | throw (IO.userError "Expected the interpreter and wire catalog")
  let some () := guards (← IO.FS.readFile engine) (← IO.FS.readFile wire)
    | throw (IO.userError "Changed self-host fetch policy")
  IO.println "Reviewed the positive self-host dispatch policy and matching wire effects."
