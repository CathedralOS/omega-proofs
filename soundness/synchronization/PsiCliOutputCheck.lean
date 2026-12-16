import PsiCliOutput

open Omega.Synchronization.Compiler.CliOutput

-- Check the declarations that the model interprets. A spelling from a
-- comment, an alias or a second declaration cannot supply the value.
private def primitiveNames : List String :=
  ["TRAPPING_ADD", "TRAPPING_SUBTRACT", "TRAPPING_MULTIPLY", "TRAPPING_DIVIDE",
   "TRAPPING_REMAINDER", "TRAPPING_SHIFT_LEFT", "TRAPPING_SHIFT_RIGHT"]

private def scalarNames : List String :=
  ["INTEGER_CONSTANT", "BOOLEAN_CONSTANT", "WRAPPING_INTEGER_ADD",
   "SATURATING_INTEGER_ADD", "WRAPPING_INTEGER_SUBTRACT", "SATURATING_INTEGER_SUBTRACT",
   "WRAPPING_INTEGER_MULTIPLY", "SATURATING_INTEGER_MULTIPLY", "BOOLEAN_NOT",
   "BOOLEAN_EQUAL", "INTEGER_EQUAL", "INTEGER_LESS_THAN",
   "INTEGER_LESS_OR_EQUAL", "INTEGER_BITWISE_AND", "INTEGER_BITWISE_OR",
   "INTEGER_BITWISE_XOR", "WRAPPING_INTEGER_SHIFT_LEFT", "WRAPPING_INTEGER_SHIFT_RIGHT",
   "INTEGER_BITWISE_NOT", "INTEGER_WIDEN", "SCALAR_CALL",
   "UNIT_CALL"]

private def structureNames : List String :=
  ["OP_STRUCTURAL_CASE_MEMBERSHIP", "OP_ESTABLISH_STRUCTURAL_ARRAY",
   "OP_ELEMENT_VIEW_LENGTH", "OP_BYTE_SEQUENCE_LENGTH", "OP_FIXED_ARRAY_LENGTH",
   "OP_BYTE_SEQUENCE_READ"]

private def scalarPrimitives := ["TRAP_ADD","TRAP_SUB","TRAP_MUL","TRAP_DIV",
  "TRAP_REM","TRAP_SHL","TRAP_SHR","TRAP_CONVERT"]

private def declarations (row : Nat) : List (String × Nat) :=
  match row with
  | 176 => primitiveNames.zip binaries
  | 197 => scalarNames.zip (List.range' 1 20 ++ [33, 34]) ++ [("CRASH_MASK_TRAP", 1)]
  | 200 => [("OP_TRAPPING_INTEGER", 91)] ++ structureNames.zip structural
  | 273 => scalarPrimitives.zip (binaries ++ [8])
  | 271 => [("TAG_CARRIER_BORROWED_VIEW", 1), ("TAG_ACCESS_SHARED_BORROW", 2),
      ("TAG_ACCESS_MUTABLE_BORROW", 3)]
  | 272 => [("TAG_BYTE_SEQUENCE", 4)]
  | _ => []

#guard primitiveNames.length == binaries.length && structureNames.length == structural.length
#guard scalarNames.length == 22

private def declared (lines : List String) (start : String) (n : Nat) : Bool :=
  match lines.filter (·.startsWith start) with
  | [line] => line == start ++ s!"{n};" || line == start ++ s!"{n}u8;"
  | _ => false

-- Whole-file hashes are checked before and after this pass. The following
-- scoped checks are review controls, not a parser or authorization path.
private abbrev Change := String × String × String
private abbrev Scope := String × List Change

private def squash (s : String) : String :=
  let lines := (s.splitOn "\n").map (·.trimAscii.toString)
  String.intercalate " " (lines.filter fun l => l != "" && !l.startsWith "//")

private def scopeBody (s head : String) : Option String := do
  if head.isEmpty then return squash s
  let [_, rest] := s.splitOn ("\n" ++ head) | none
  let indent := (head.takeWhile (· == ' ')).toString
  let stop := "\n" ++ indent ++ "}\n"
  let body :: _ :: _ := rest.splitOn stop | none
  return squash body

private def ordered (s : String) : List Change → Bool
  | [] => true
  | (phrase, _, _) :: more =>
    match s.splitOn (squash phrase) with
    | [_, rest] => ordered rest more
    | _ => false

private def review (root : System.FilePath) (row : Nat) (path : String)
    (scopes : List Scope) : IO Unit := do
  let source := "\n" ++ (← IO.FS.readFile (root / path)) ++ "\n"
  let lines := source.splitOn "\n"
  let mut checks := 0
  for (name, n) in declarations row do
    let start := "public const " ++ name ++ ": u8 = "
    let changed := lines.map fun l => if l.startsWith start then start ++ s!"{n+1}u8;" else l
    unless declared lines start n && !declared changed start n do
      throw (IO.userError s!"Unexpected wire value {path} {name}")
    checks := checks + 1
  if row == 200 then
    let alias := "use {psi_semantics_proof_bearing_scalar}/proof_bearing_scalar.omg as scalar;"
    unless (lines.filter (·.endsWith " as scalar;")) == [alias] do
      throw (IO.userError "Expected the shared scalar module")
    for (tag,actual) in (primitiveNames ++ ["TRAPPING_CONVERT"]).zip scalarPrimitives do
      let start := "public const " ++ tag ++ ": u8 = "
      let exact := fun (s : List String) => (s.filter (·.startsWith start)) == [start ++ "|scalar|::" ++ actual ++ ";"]
      unless exact lines && !exact (lines.map fun l => if l.startsWith start then start ++ "0;" else l) do
        throw (IO.userError s!"Unexpected alias {path} {tag}")
      checks := checks + 1
  for (head, changes) in scopes do
    let some body := scopeBody source head | throw (IO.userError s!"Missing {path} {head}")
    unless !changes.isEmpty && ordered body changes do
      throw (IO.userError s!"Review the ordered guards in {path} {head}")
    for (phrase, before, after) in changes do
      let original := squash phrase
      let changed := body.replace original (original.replace before after)
      if body == changed || ordered changed changes then
        throw (IO.userError s!"Ineffective change in {path} {head} {before}")
      checks := checks + 1
  if checks == 0 then throw (IO.userError s!"No controls for {path}")
  IO.println s!"{row}\t{path}\t{checks}"

private def codec (root : System.FilePath) (hosted : Bool) : IO Unit := do
  review root 183
    "source/subsystems/compiler/psi/artifact/codec/publication/canonical_publish.omg" [
    ("public machine append_program_entry(", [
      (r#"!|pub_entry|::digest_is_nonzero(@physical_source_digest) || !program_target_available(input, target)
        -> false,"#,
       "!program_target_available", "program_target_available")]),
    ("public machine program_target_available(", [
      (r#"count < input.interfaces.entries.length && target.length > 0 && used <= input.name_pool.length &&
        target.length <= input.name_pool.length - used && available(@input.interfaces.entries[..count],
        @input.name_pool[..used], target, 0)"#,
       "target.length > 0", "true")]),
    ("machine valid_borrowed_byte_view(", [
      (r#"spec.has_target_access && spec.target_type == 0u64 && spec.array_length == 0u64 && spec.field_count
        == 0u64 && spec.case_count == 0u64 && ((spec.target_access == |sfield|::TAG_ACCESS_SHARED_BORROW &&
        spec.multiplicity == |decl_tags|::MULTIPLICITY_UNRESTRICTED) || (spec.target_access ==
        |sfield|::TAG_ACCESS_MUTABLE_BORROW && spec.multiplicity == |decl_tags|::MULTIPLICITY_AFFINE))"#,
       "MULTIPLICITY_AFFINE", "MULTIPLICITY_UNRESTRICTED")]),
    ("public machine borrowed_byte_carrier(", [
      ("tag: |sfield|::TAG_CARRIER_BORROWED_VIEW, access: access, capacity: 0u64",
       "access: access", "access: 0")]),
    ("machine write_borrowed_byte_view(", [
      (r#"let status: u8 = |decl_wire|::write_u8(writer, bytes, |stype|::TAG_BYTE_SEQUENCE); transition status
        == |decl_err|::CODEC_OK { false -> status,"#,
       "TAG_BYTE_SEQUENCE", "TAG_REFERENCE"),
      (r#"let carrier: |sfield|::ByteSequenceCarrierRecord = borrowed_byte_carrier(access); let cur:
        |sfield|::WireCursor = |sfield|::encode_byte_sequence_carrier(bytes, writer.offset, carrier);"#,
       "borrowed_byte_carrier(access)", "borrowed_byte_carrier(0)"),
      (r#"cur.code == |sfield|::ERR_BUFFER_TOO_SMALL -> |decl_err|::CODEC_ERR_UNEXPECTED_END, cur.code !=
        |sfield|::OK -> |decl_err|::CODEC_ERR_INVALID_TAG, _ -> { writer.offset = cur.offset;"#,
       "!=", "==")]),
    ("machine crashing_scalar_call(", [
      (r#"|scalar|::direct_call(op.kind) && id > 0 && id <= input.machine_count && id <= input.machines.length
        && input.machines[id - 1].promises.crash_mask != 0"#,
       "id - 1", "id")]),
    ("machine mixed_parameter_coordinates(", [
      (r#"transition order_off == order_count && scalar_off == spec.param_count && struct_off ==
        (spec.structural_param_count as u64) { true -> {}, false -> { writer.ok = false;"#,
       "scalar_off ==", "scalar_off <=")]),
    ("    machine shared_byte_field(", [
      (r#"carrier.tag == |sfield|::TAG_CARRIER_BORROWED_VIEW && carrier.access ==
        |sfield|::TAG_ACCESS_SHARED_BORROW && carrier.capacity == 0 && link < owner
        && valid_field_link(input, link, true, 0)"#,
       "link < owner", "link <= owner")]),
    ("    machine validate_field_slice(", [
      ("|sfield|::FieldType::ByteSequence { carrier } -> shared_byte_field(input, owner, f.inline_carrier, carrier),",
       "f.inline_carrier", "owner"),
      (r#"|sfield|::FieldType::PredicateByteSequence { value } ->
        |sfield|::is_valid_nonempty_predicate_bits(value.predicate_bits) &&
        match value.carrier.tag == |sfield|::TAG_CARRIER_BORROWED_VIEW {
        true -> shared_byte_field(input, owner, f.inline_carrier, value.carrier),
        false -> f.inline_carrier == 0"#,
       "false -> f.inline_carrier == 0", "false -> true")]),
    ("    machine walk_machines(", [
      (r#"scratch.coverage_owners[machine_index] = match scratch.crash_count[machine_index] != 0 ||
        machine_calls_crashing( input, spec, spec.block_count ) { true -> 1, false -> 0"#,
       "|| machine_calls_crashing", "&& machine_calls_crashing")]),
    ("public machine canonical_push_evidence_seal(", [
      (r#"transition machine_id == 0u64 || obligation_id == 0u64 || payload.length == 0u64 || seal_idx >=
        CANONICAL_MAX_EVIDENCE_SEALS || payload_off > CANONICAL_MAX_EVIDENCE_PAYLOAD_BYTES || payload.length
        > CANONICAL_MAX_EVIDENCE_PAYLOAD_BYTES - payload_off { true -> false,"#,
       "obligation_id == 0u64", "false")]),
    ("public machine canonical_push_safety_int_seal_with_facts(", [
      (r#"(!is_shift && !|scalar|::same_type(left_type, right_type)) || input.evidence_seal_count >=
        CANONICAL_MAX_EVIDENCE_SEALS -> false,"#,
       "!is_shift", "is_shift"),
      (r#"let ok: bool = match is_shift { true -> |evidence|::encode_shift(@mutable payload, id, op_tag,
        left_type, right_type, left_id, right_id, left_fact, right_fact), false ->
        |evidence|::encode(@mutable payload, id, op_tag, left_type, left_id, right_id, left_fact,
        right_fact)"#,
       "encode_shift", "encode"),
      (r#"transition ok && size <= payload.bytes.length { true -> canonical_push_evidence_seal(input,
        machine_id, obligation_id, @payload.bytes[..size]), false -> false"#,
       "obligation_id", "machine_id")]),
    ("machine encode_operation_evidence_seals(", [
      (r#"let w0: |codec_bytes|::WriteResult = |codec_bytes|::write_u64(out, pos, seal.machine_id); let w1:
        |codec_bytes|::WriteResult = match w0.ok { true -> |codec_bytes|::write_u64(out, w0.next_pos,
        seal.obligation_id),"#,
       "seal.obligation_id", "seal.machine_id"),
      (r#"true -> |codec_bytes|::write_bytes(out, w1.next_pos, @input.evidence_payload_bytes[p_off..p_off +
        p_len]),"#,
       "p_off..", "0.."),
      (r#"|digest|::dde_init(@mutable dde, "psi-obligation-evidence-fingerprint\0");
        |digest|::dde_bytes(@mutable dde, @out[seal_start..seal_end]); let seal_fp: [u8; 32] =
        |digest|::dde_finish(@dde); let w3: |codec_bytes|::WriteResult = |codec_bytes|::write_bytes(out,
        seal_end, @seal_fp[..]);"#,
       "seal_start..seal_end", "pos..pos")]),
    ("machine encode_operation_evidence_section(", [
      (r#"let w0: |codec_bytes|::WriteResult = |codec_bytes|::write_bytes(out, 0u64, "PSIOEVD\0\x01\0\x8F\0");
        let w1: |codec_bytes|::WriteResult = match w0.ok { true -> |codec_bytes|::write_bytes(out, 12u64,
        @fp[..]),"#,
       "@fp[..]", "@fp[..0]"),
      ("true -> |codec_bytes|::write_u32(out, 44u64, input.evidence_seal_count as u32),",
       "input.evidence_seal_count", "0")]),
    ("public machine publish_canonical_psiart_v4(", [
      (r#"let sem_res: |codec_bytes|::WriteResult = encode_semantic_module(input, scratch); transition
        !sem_res.ok || sem_res.next_pos > CANONICAL_MAX_SEMANTIC_BYTES { true -> fail,"#,
       "!sem_res.ok", "sem_res.ok"),
      (r#"let ev_res: |codec_bytes|::WriteResult = encode_operation_evidence_section( input, @fp, @mutable
        scratch.evidence_bytes[..] ); transition !ev_res.ok || ev_res.next_pos >
        CANONICAL_MAX_EVIDENCE_BYTES { true -> fail,"#,
       "!ev_res.ok", "ev_res.ok")])]
  review root 185
    "source/subsystems/compiler/psi/artifact/codec/integer_evidence.omg" [
    ("machine division(", [
      (r#"let exact: bool = operation == |wire|::OP_EXACT_INTEGER_DIVIDE || operation ==
        |wire|::OP_EXACT_INTEGER_REMAINDER; match operation >= |wire|::OP_EXACT_INTEGER_DIVIDE && operation
        <= |wire|::OP_SATURATING_INTEGER_REMAINDER { true -> |goal|::fixed_division_goal(ty, exact), false
        -> |goal|::DivisionGoal { .. }"#,
       "<=", "<")]),
    ("public machine encode_goal(", [
      (r#"let ty: |scalar|::ScalarType = integer_type(site.sign, site.width); let source: |scalar|::ScalarType
        = integer_type(site.input_sign, site.input_width);"#,
       "site.input_width", "site.width"),
      (r#"w.cursor = |bytes|::WriteResult { ok: true, next_pos: 0 }; w.carrier = ty; w.left = site.left;
        w.right = site.right; transition { ty.tag != |places|::SCALAR_INTEGER || source.tag !=
        |places|::SCALAR_INTEGER -> false,"#,
       "source.tag", "ty.tag"),
      (r#"let shape: u8 = |goal|::exact_cast_goal_shape(input, meta); transition bounds.valid &&
        |goal|::fixed_bounds(input).valid && shape != |goal|::PROP_ERR { false -> false,"#,
       "shape !=", "shape =="),
      (r#"site.operation == |wire|::OP_EXACT_INTEGER_SHIFT_LEFT || site.operation ==
        |wire|::OP_EXACT_INTEGER_SHIFT_RIGHT -> { let q: RangeGoal = shift_range(site.operation, ty,
        source); transition q.formed { false -> false,"#,
       "q.formed", "true"),
      (r#"let shape: u8 = arithmetic_shape(meta, op, site.left == site.right); transition bounds.valid &&
        shape != |goal|::PROP_ERR { false -> false,"#,
       "site.left == site.right", "true"),
      (r#"let q: |goal|::DivisionGoal = division(meta, site.operation); transition q.alternatives > 0 { false
        -> false,"#,
       "> 0", ">= 0")]),
    ("public machine encode(", [
      (r#"identity == 0 || left == 0 || right == 0 || ty.tag != |places|::SCALAR_INTEGER -> false, math != 0
        -> arithmetic(w, identity, math, meta, lhs, rhs),"#,
       "identity == 0", "false")]),
    ("machine arithmetic(", [
      ("!bounds.valid || shape == |goal|::PROP_ERR -> false,",
       "!bounds.valid", "bounds.valid")]),
    ("public machine encode_shift(", [
      (r#"!cb.valid || !x.known || !y.known || !x.constant || !y.constant -> false, left == right &&
        x.endpoint != y.endpoint -> false, y.endpoint < 0 || shift >= (ty.width as u64) -> false, shift >=
        64 -> false,"#,
       "shift >= (ty.width", "shift > (ty.width")]),
    ("machine encode_range(", [
      (r#"!q.formed || !b.valid || identity == 0 || (q.scalar_count > 0 && !a.known) || (q.scalar_count == 2
        && !z.known) -> false,"#,
       "!q.formed", "q.formed")])]
  review root 190
    "source/subsystems/compiler/psi/artifact/codec/inspection/scalar_inspection.omg" ((if hosted then [
      ("public machine read_program(", [
        (r#"read_owned(bytes, limits, target, parameters, operations, arguments, false)"#,
         "false", "true")]),
      ("public machine read_for_native_admission(", [
        ("read_owned(bytes, limits, target, parameters, operations, arguments, true)",
         "true", "false")]),
      ("machine read_owned(", [
        ("match inspect_program(bytes, limits, target, parameters, operations, arguments, native_admission, @mutable scratch)",
         "native_admission", "true")]),
      ("public machine inspect_program(", [
        ("close_scalar(bytes, @bytes[start..start + len], scratch, layout, size, target, parameters, operations, arguments, native_admission)",
         "native_admission", "true")]),
      ("machine close_scalar(", [
        ("|scalar|::reset_blocks(@mutable scratch.summary.blocks);", "reset_blocks", "skip"),
        (r#"sites.exhausted || (size != 0 && !within_work(sites.work, bytes.length, parameters.length,
          operations.length)) -> InspectionStatus::RecordRefusal { reason:
          |records|::InspectionRecords::ResourceLimit }, !|records|::valid_goals(artifact, layout, @sites,
          @scratch.goals[..], size) -> InspectionStatus::RecordRefusal { reason: |records|::InspectionRecords::InvalidEvidence },"#,
         "!|records|", "|records|"),
        (r#"layout.sections.has_publication && !validate_attached_publication(@scratch.metadata, @module.counts, @scratch.tables)
          -> InspectionStatus::RecordRefusal { reason: |records|::InspectionRecords::InvalidDeclarations },"#,
         "!validate_attached", "validate_attached"),
        (r#"selected && (root == 0 || !matches_entry(layout.entry, root)) -> InspectionStatus::UnsupportedShape,
          !selected && layout.seal_count != 0 -> InspectionStatus::UnsupportedShape,"#,
         "!matches_entry", "matches_entry"),
        (r#"record_count > scratch.tables.structural_types.length -> InspectionStatus::UnsupportedShape,
          !|scope|::bind_program_graph(bytes, layout.next_semantic_table, identities, @mutable scratch.types[..],
          @scratch.tables, @module.counts, root, @scratch.ids[count..count + size], @mutable scratch.graph, record_count != 0) ->
          InspectionStatus::UnsupportedShape,"#,
         "@scratch.ids[count..count + size]", "@scratch.ids[count..count]"),
        ("matched_seal_count: sites.matched, counts: module.counts,",
         "module.counts", "selected_counts"),
        (r#"!|report|::synchronization_free(bytes, @decoded, @scratch.tables) -> InspectionStatus::UnsupportedShape,"#,
         "@decoded", "@selected"),
        (r#"!bodies(bytes, native_admission, @scratch.tables.structural_types[..record_count],
          @scratch.tables.scalar_invariant_offsets[..], @scratch.graph, @scratch.scalar_types[..], parameters, operations, arguments,
          @mutable scratch.summary, @mutable reach.heads[..], 0, 0, 0, 0) -> InspectionStatus::UnsupportedShape,"#,
         "native_admission", "true"),
        (r#"!call_rows(@scratch.graph, @scratch.summary, @mutable reach, 0) || !linked(@scratch.graph, @reach, @scratch.summary, parameters,
          operations, arguments, 0) -> InspectionStatus::UnsupportedShape, _ -> InspectionStatus::Program"#,
         "!linked", "linked")]),
    ] else [
      ("public machine read_program(", [
        (r#"inspect_program(bytes, limits, target, parameters, operations, arguments, false)"#,
         "false", "true")]),
      ("public machine read_for_native_admission(", [
        ("inspect_program(bytes, limits, target, parameters, operations, arguments, true)",
         "true", "false")]),
      ("machine close_scalar(", [
        (r#"sites.exhausted || (size != 0 && !within_work(sites.work, bytes.length, parameters.length,
          operations.length)) -> Inspection::RecordRefusal { reason:
          |records|::InspectionRecords::ResourceLimit }, !|records|::valid_goals(artifact, layout, @sites,
          goals, size) -> Inspection::RecordRefusal { reason: |records|::InspectionRecords::InvalidEvidence },"#,
         "!|records|", "|records|"),
        (r#"layout.sections.has_publication && !validate_attached_publication(metadata, @module.counts, @tables)
          -> Inspection::RecordRefusal { reason: |records|::InspectionRecords::InvalidDeclarations },"#,
         "!validate_attached", "validate_attached"),
        (r#"selected && (root == 0 || !matches_entry(layout.entry, root)) -> Inspection::UnsupportedShape,
          !selected && layout.seal_count != 0 -> Inspection::UnsupportedShape,"#,
         "!matches_entry", "matches_entry"),
        (r#"record_count > tables.structural_types.length -> Inspection::UnsupportedShape,
          !|scope|::bind_program_graph(bytes, layout.next_semantic_table, identities, @mutable types[..],
          @tables, @module.counts, root, @ids[count..count + size], @mutable graph, record_count != 0) ->
          Inspection::UnsupportedShape,"#,
         "@ids[count..count + size]", "@ids[count..count]"),
        ("matched_seal_count: sites.matched, counts: module.counts,",
         "module.counts", "selected_counts"),
        (r#"!|report|::synchronization_free(bytes, @decoded, @tables) -> Inspection::UnsupportedShape,"#,
         "@decoded", "@selected"),
        (r#"!bodies(bytes, native_admission, @tables.structural_types[..record_count],
          @tables.scalar_invariant_offsets[..], @graph, @scalar_types[..], parameters, operations, arguments,
          @mutable summary, @mutable reach.heads[..], 0, 0, 0, 0) -> Inspection::UnsupportedShape,"#,
         "native_admission", "true"),
        (r#"!call_rows(@graph, @summary, @mutable reach, 0) || !linked(@graph, @reach, @summary, parameters,
          operations, arguments, 0) -> Inspection::UnsupportedShape, _ -> Inspection::Program { summary: move
          summary }"#,
         "!linked", "linked")]),
    ]) ++ [
    ("machine has_crashing_call(", [
      (r#"remaining == 0 || first >= operations.length -> false, |scalar|::direct_call(operations[first].kind)
        && operations[first].constant != 0 -> true, _ -> has_crashing_call(operations, first + 1, remaining
        - 1)"#,
       "constant != 0", "constant == 0")]),
    ("machine bodies(", [
      (r#"let crashing_call: bool = body.ok && has_crashing_call(operations, first_operation,
        body.operation_count);"#,
       "first_operation", "0"),
      (r#"!body.ok || body.next_offset != machine_row.decl.machine_end || body.parameter_count > pc -
        first_parameter || body.operation_count > oc - first_operation -> false,"#,
       "!=", "=="),
      (r#"(native_admission && !|scalar|::supports_native_output(@body)) || (!native_admission &&
        !|scalar|::supports_scalar_output(@body)) -> false,"#,
       "supports_scalar_output", "supports_native_output"),
      (r#"(body.tail_count != 0 || crashing_call) && !machine_row.owns_obligations -> false,"#,
       "!machine_row", "machine_row"),
      (r#"machine_row.owns_obligations && body.tail_count == 0 && !body.has_crash_exit &&
        !body.has_trapping_integer && !crashing_call && !|scalar|::proves_dispatch_arrival(bytes,
        invariant_offsets, owner, @summary.blocks, @body, @operations[first_operation..oc], arguments) ->
        false,"#,
       "!|scalar|::proves_dispatch_arrival", "|scalar|::proves_dispatch_arrival")]),
    ("machine check_calls(", [
      (r#"(caller_ops[operation_index].kind >= |scalar|::INTEGER_CONSTANT && caller_ops[operation_index].kind
        <= |scalar|::INTEGER_WIDEN) || |scalar|::local_record_operation(caller_ops[operation_index].kind) ||
        (caller.body.has_trapping_integer && |scalar|::is_trapping_binary(@caller_ops[operation_index])) ->
        check_calls(graph, reach, summary, params, caller_params, caller_ops, arguments, caller,
        operation_index + 1), !|scalar|::direct_call(caller_ops[operation_index].kind) -> false,"#,
       "is_trapping_binary", "is_trapping_shift"),
      (r#"let crashes_covered: bool = (callee.body.crash_mask & caller.body.crash_mask) ==
        callee.body.crash_mask; transition crashes_covered && (!recursive ||
        !graph.rows[source].decl.envelope_terminates) && callee.first_parameter <= params.length"#,
       "crashes_covered &&", "true &&")])])
  review root 191
    "source/subsystems/compiler/psi/artifact/declaration-encoding/wire.omg" [
    ("public machine skip_fixed_bytes(", [
      (r#"match start_offset <= bytes.length && byte_count <= bytes.length - start_offset {
        false -> |err|::CODEC_ERR_UNEXPECTED_END, true -> {
        reader.offset = start_offset + byte_count;"#, "<= bytes.length - start_offset", "<= bytes.length")]),
    ("public machine read_u32_list_count(", [
      (r#"let n: ReadU64Result = read_bounded_count(reader, bytes, 4);
        transition { n.status != |err|::CODEC_OK -> n,
        n.value > U32_MAX_U64 -> ReadU64Result { status: |err|::CODEC_ERR_UNEXPECTED_END, value: 0 },"#,
       "U32_MAX_U64", "bytes.length"),
      (r#"let status: u8 = skip_fixed_bytes(reader, bytes, n.value * 4);
        ReadU64Result { status: status, value: n.value }"#, "* 4", "* 2")])]
  review root 197
    "source/subsystems/compiler/psi/artifact/wire/codecs/machines/scalar_machine_body.omg" [
    ("public machine local_record_operation(", [
      (r#"kind == |structural|::OP_STRUCTURAL_SCALAR_FIELD_STORE || kind ==
        |structural|::OP_SCALAR_STRUCTURAL_FIELD || kind == |structural|::OP_ESTABLISH_ZEROED_STRUCTURAL ||
        case_constructor(kind) || local_move(kind) || kind == |structural|::OP_ESTABLISH_RECORD || kind ==
        |structural|::OP_PRIMITIVE_SCALAR_READ_PROJECTED"#,
       "local_move(kind)", "true")]),
    ("machine read_operations(", [
      (r#"body.has_safety_obligations = body.has_safety_obligations || op.obligation != 0;
        body.has_trapping_integer = body.has_trapping_integer || op.kind ==
        |structural|::OP_TRAPPING_INTEGER;"#,
       "|| op.obligation", "&& op.obligation")]),
    ("machine operands(", [
      (r#"op.kind == |structural|::OP_TRAPPING_INTEGER -> { let primitive: |cursor|::ReadU8Result =
        |cursor|::cursor_byte(bytes, pos); op.constant = primitive.value as u64; transition primitive.ok &&
        is_trapping_binary(op) { false -> false,"#,
       "is_trapping_binary(op)", "true"),
      (r#"transition operands_ok && needs_safety_obligation(op.kind) { false -> operands_ok, true -> { let
        obligation: |cursor|::ReadU64Result = |cursor|::cursor_u64(bytes, pos); op.obligation =
        obligation.value; obligation.ok && obligation.value != 0"#,
       "obligation.value != 0", "true"),
      (r#"target.id != site.callee || !empty_lists(bytes, pos, 3) || (op.kind == UNIT_CALL &&
        !empty_lists(bytes, pos, 2)) -> false, _ -> { let mask: u8 = read_crash_routes_mask(bytes, pos);
        op.constant = mask as u64; mask != 255u8"#,
       "target.id != site.callee", "false")]),
    ("machine published_writes(", [
      (r#"body.has_empty_write_frame = tag.ok && tag.value == 1 && count_is(bytes, pos, 0);"#,
       "tag.value == 1", "true")]),
    ("machine check_values(", [
      (r#"native_admission && valid_guards(table, block_slot, params, body, ops, at, guards) &&
        (declared_crash( body.crash_mask, cause ) || impossible_crash_guard(table, body, ops, row.id).value
        != 0)"#,
       "native_admission", "true")]),
    ("public machine is_trapping_binary(", [
      (r#"operation.kind == |structural|::OP_TRAPPING_INTEGER && operation.constant >=
        (|structural|::TRAPPING_ADD as u64) && operation.constant <= (|structural|::TRAPPING_SHIFT_RIGHT as
        u64)"#,
       "TRAPPING_SHIFT_RIGHT", "TRAPPING_CONVERT")]),
    ("public machine supports_scalar_output(", [
      (r#"body.ok && body.has_empty_write_frame && !body.has_trapping_integer && !body.has_safety_obligations"#,
       "!body.has_safety_obligations", "true")]),
    ("public machine supports_native_output(", [
      (r#"supports_scalar_output(body) || (body.ok && !body.has_safety_obligations &&
        body.has_trapping_integer && !body.has_empty_write_frame &&"#,
       "!body.has_safety_obligations", "true"),
      ("(body.crash_mask & CRASH_MASK_TRAP) != 0)",
       "CRASH_MASK_TRAP", "CRASH_MASK_ALL")])]
  review root 199
    "source/subsystems/compiler/psi/artifact/wire/codecs/scalars/scalar_module_declarations.omg" [
    ("public machine bind_program_graph(", [
      (r#"!admissible_tables(counts, root != 0, local_records) || count > graph.rows.length ||
        tables.proof_scope_end > bytes.length -> false, local_records && root == 0 &&
        !natural_layouts(bytes, tables, counts, false) -> false,"#,
       "!natural_layouts", "natural_layouts"),
      (r#"!decode_declaration_graph(@bytes[0..tables.proof_scope_end], @mutable p, identities, parameters,
        graph) -> false, graph.count != count || p.offset != tables.proof_scope_end -> false,"#,
       "p.offset !=", "p.offset >"),
      (r#"root != 0 && !select_closure(graph, root, evidence) -> false, graph.has_entry_requirements -> false,
        _ -> bind_machines(bytes, tables, graph, 0)"#,
       "!select_closure", "select_closure")]),
    ("public machine select_closure(", [
      (r#"graph.count > graph.rows.length || !enqueue(@mutable selection, root, graph.count) -> false,
        !visit(@mutable selection, graph, 0) || !seals_outside(@selection, graph.count, evidence, 0) ->
        false,"#,
       "!seals_outside", "seals_outside"),
      (r#"graph.has_entry_requirements = false; compact(graph, @selection, 0, 0, 0); graph.count ==
        selection.count"#,
       "graph.count == selection.count", "true")]),
    ("    machine seals_outside(", [
      (r#"let owner: u64 = evidence[index].start; transition { owner > machine_count || owner >
        selection.seen.length -> false, owner > 0 && selection.seen[owner - 1] -> false, _ ->
        seals_outside(selection, machine_count, evidence, index + 1)"#,
       "owner - 1", "owner")])]
  review root 200
    "source/subsystems/compiler/psi/artifact/wire/codecs/structural/structural_operation_encode.omg" [
    ("public machine encode_trapping_integer(", [
      (r#"let row: |scalar|::ProofBearingRow = |scalar|::trapping_row(op.primitive);
        let unary: bool = row.operands == |scalar|::OPERANDS_EXACT_CAST;
        let size: u64 = match unary { true -> 10, false -> 18 };"#, "10", "9"),
      (r#"!row.valid -> |codec|::CODEC_ERR_INVALID_TAG,
        op.first == 0 || (!unary && op.second == 0) -> |codec|::CODEC_ERR_ZERO_IDENTITY,
        !has_capacity(writer.offset, buf.length, size) -> |codec|::CODEC_ERR_UNEXPECTED_END,"#,
       "!row.valid", "row.valid"),
      ("true -> |wire|::write_id(@mutable cursor, buf, op.first),", "op.first", "op.second"),
      (r#"let status: u8 = match left == |codec|::CODEC_OK && !unary {
        true -> |wire|::write_id(@mutable cursor, buf, op.second),"#, "!unary", "unary")]),
    ("public machine encode_establish_array(", [
      (r#"let structural: bool = operation == OP_ESTABLISH_STRUCTURAL_ARRAY; let payload: SizeCheck =
        validate_ids_size(elements); let extra: u64 = match structural { true -> elements.length *| 5, false
        -> 0"#,
       "5", "4"),
      (r#"!structural && operation != OP_ESTABLISH_SCALAR_ARRAY -> |codec|::CODEC_ERR_INVALID_TAG,
        payload.status != |codec|::CODEC_OK -> payload.status, total.status != |codec|::CODEC_OK ->
        total.status, !has_capacity(writer.offset, buf.length, total.size) ->
        |codec|::CODEC_ERR_UNEXPECTED_END,"#,
       "!has_capacity", "has_capacity"),
      (r#"let size: u8 = |wire|::write_len(@mutable cursor, buf, elements.length); match size ==
        |codec|::CODEC_OK { true -> owned(@mutable cursor, buf, elements, 0), false -> size"#,
       "owned(", "borrowed(")]),
    ("public machine is_collection_length(", [
      (r#"opcode == OP_ELEMENT_VIEW_LENGTH || opcode == OP_BYTE_SEQUENCE_LENGTH || opcode ==
        OP_FIXED_ARRAY_LENGTH"#,
       "OP_FIXED_ARRAY_LENGTH", "OP_BYTE_SEQUENCE_READ")]),
    ("public machine encode_collection_length(", [
      (r#"!is_collection_length(opcode) -> |codec|::CODEC_ERR_INVALID_TAG, source.access ==
        |tags|::ACCESS_WRITE_ONLY_BORROW -> |codec|::CODEC_ERR_MALFORMED_STRUCTURAL, opcode ==
        OP_FIXED_ARRAY_LENGTH && source.access != |tags|::ACCESS_SHARED_BORROW ->
        |codec|::CODEC_ERR_MALFORMED_STRUCTURAL, _ -> encode_single_argument(writer, buf, opcode, source)"#,
       "!=", "==")]),
    ("machine encode_single_argument(", [
      (r#"let s0: u8 = |wire|::write_u8(@mutable cursor, buf, opcode); let s1: u8 = match s0 ==
        |codec|::CODEC_OK { true -> |operands|::encode_structural_argument(@mutable cursor, buf, source),"#,
       "buf, source", "buf, other")]),
    ("public machine encode_structural_case_membership(", [
      (r#"match variant == 0u64 { true -> |codec|::CODEC_ERR_ZERO_IDENTITY, false -> encode_place_read(writer,
        buf, OP_STRUCTURAL_CASE_MEMBERSHIP, source, path, variant)"#,
       "variant ==", "variant !=")]),
    ("machine encode_place_read(", [
      (r#"let fixed: u64 = match tag == OP_STRUCTURAL_CASE_MEMBERSHIP { true -> 17u64, false -> 9u64 }; match
        source == 0u64 { true -> |codec|::CODEC_ERR_ZERO_IDENTITY, false -> { let sz_path: SizeCheck =
        validate_operand_path_size(path, false);"#,
       "17u64", "9u64"),
      (r#"let status: u8 = match s2 == |codec|::CODEC_OK && tag == OP_STRUCTURAL_CASE_MEMBERSHIP { true ->
        |wire|::write_id(@mutable cursor, buf, variant), false -> s2"#,
       "buf, variant", "buf, source")]),
    ("public machine encode_byte_sequence_read(", [
      (r#"source.access == |tags|::ACCESS_WRITE_ONLY_BORROW -> |codec|::CODEC_ERR_MALFORMED_STRUCTURAL, _ ->
        encode_measured_access(writer, buf, OP_BYTE_SEQUENCE_READ, source, index, 0, length, obligation)"#,
       "length, obligation", "length, 0")]),
    ("machine encode_measured_access(", [
      (r#"let range: bool = opcode != OP_BYTE_SEQUENCE_READ; let fixed: u64 = match range { true -> 33, false
        -> 25 }; match start == 0u64 || (range && end == 0u64) || length == 0u64 || obligation == 0u64 {
        true -> |codec|::CODEC_ERR_ZERO_IDENTITY,"#,
       "obligation == 0u64", "false"),
      (r#"let s0: u8 = |wire|::write_u8(@mutable cursor, buf, opcode); let s1: u8 = match s0 ==
        |codec|::CODEC_OK { true -> |operands|::encode_structural_argument(@mutable cursor, buf, source),"#,
       "buf, source", "buf, other"),
      (r#"true -> |wire|::write_id(@mutable cursor, buf, start), false -> s1 }; let s3: u8 = match s2 ==
        |codec|::CODEC_OK && range { true -> |wire|::write_id(@mutable cursor, buf, end),"#,
       "&& range", ""),
      (r#"true -> |wire|::write_id(@mutable cursor, buf, length), false -> s3 }; let s5: u8 = match s4 ==
        |codec|::CODEC_OK { true -> |wire|::write_id(@mutable cursor, buf, obligation),"#,
       "buf, obligation", "buf, length")])]

private def codegen (root : System.FilePath) (hosted : Bool) : IO Unit := do
  review root 12
    "source-rust/subsystems/compiler/build/publication/publication.rs" [
    ("", [
      ("mod alpha; use alpha::publish_alpha_tape;",
       "publish_alpha_tape", "publish_psi")]),
    ("fn publish_psi(", [
      (r#"let psi_path = build_dir.join(format!("{stem}.psi")); let psi_bytes = artifact.to_bytes(); let
        staged_products = [stage_exact_bytes(&psi_path, &psi_bytes, false)?];
        install_staged_files(&staged_products)"#,
       "&psi_bytes", "&other_bytes")])]
  review root 18
    "source-rust/subsystems/compiler/psi-to-code/driver/driver.rs" [
    ("fn produce_inner(", [
      (r#"let artifact = retained.shared_artifact(); let proposal = retained.native_realization_proposal();"#,
       "retained.shared_artifact", "other.shared_artifact"),
      (r#"synchronization::admit( artifact.semantic_module(), execution.scope().reach().machines(), engine,
        )?; let exports = image::components::bind("#,
       "artifact.semantic_module", "other.semantic_module"),
      (r#"let contained = retained.authorization().is_contained(); if engine == ExecutionEngine::Native &&
        !contained {"#,
       "!contained", "contained"),
      ("admission.providers.engine = engine;",
       "= engine", "= ExecutionEngine::Psi"),
      ("|| admit_realization(artifact, input, proposal, &execution, &admission),",
       "&admission", "&other"),
      ("Err(_) => BoundaryCounts::input(input, \"abstract_ops\"), } }, )?;",
       ")?;", ");"),
      (r#"if engine == ExecutionEngine::Psi { let provisions = realization.runtime_provisions.ok_or_else(|| {"#,
       "ok_or_else", "unwrap_or_else"),
      ("return Ok(Produced::Runtime(provisions, components.products));",
       "return ", ""),
      ("retained.authorization().authorized().map_err(|reason| {",
       "authorized", "unchecked"),
      (r#".with_refusal_kind(diagnostics::NativeRefusalKind::ProducerAuthorizationRequired), ] })?;"#,
       ")?;", ");"),
      (r#"match target.machine_model() { target::MachineModel::Stack => { if cohort.is_some() { return
        Err(vec![Diagnostic::error("#,
       "is_some", "is_none"),
      ("let product = stack::produce(",
       "stack::", "register::"),
      (r#"target::MachineModel::Register => { let planning =
        image::plan_callables::NativeProgramPlanningRequest {"#,
       "Register", "Stack"),
      ("register::produce(",
       "register::", "stack::")])]
  if hosted then
    review root 164
      "source/subsystems/compiler/psi-to-code/driver/canonical_native_pipeline/canonical_native_pipeline.omg" [
      ("public machine allocation_summary(", [
        ("workspace.completed", "workspace.completed", "other")]),
      ("machine run_canonical_native_pipeline(", [
        ("workspace.completed = AllocationSummary { .. };", "workspace.completed", "other"),
        ("compile_batches(input, selected_profile, workspace, image_output, 0, limit, front, 0, 0, 0, input.function_count)",
         "input.function_count", "0")]),
      ("machine compile_batches(", [
        ("transition !front.admitted { true -> CanonicalNativeResult { admitted: false,",
         "!front", "front"),
        (r#"let abi: u8 = abi_for_profile(selected_profile); let alloc_status: u32 =
          |stage03_allocate|::allocate_selected_instructions(@workspace.selected_program, abi, @mutable
          workspace.bound_program); transition alloc_status != |bound_ir|::ALLOC_OK ||
          !workspace.bound_program.admitted {"#,
         "||", "&&"),
        (r#"let emitted: |stage04_emit|::EmittedNativeImage = |stage04_emit|::emit_batch(
          @workspace.bound_program, selected_profile,"#,
         "selected_profile", "other_profile"),
        (r#"emitted.status == |stage04_emit|::EMIT_BATCH_PENDING && limit < input.function_count -> {"#,
         "limit <", "limit >"),
        ("transition next > limit && remaining > 0 {", "next >", "next <"),
        (r#"!emitted.admitted || emitted.status != |stage04_emit|::EMIT_OK || limit != input.function_count ->
          CanonicalNativeResult { admitted: false,"#,
         "!emitted", "emitted"),
        (r#"admitted: true, failed_stage: STAGE_NONE, status_code: |stage04_emit|::EMIT_OK, refusal_site: 0u64,
          entry_machine_id: input.entry_machine_id, machine_count: input.function_count,"#,
         "input.entry_machine_id", "0u64")])]
  else
    review root 164
      "source/subsystems/compiler/psi-to-code/driver/canonical_native_pipeline/canonical_native_pipeline.omg" [
      ("public machine allocation_summary(", [
        ("admitted: workspace.bound_program.admitted,",
         "workspace.bound_program.admitted", "true")]),
      ("machine run_canonical_native_pipeline(", [
        ("transition !front.admitted { true -> CanonicalNativeResult { admitted: false,",
         "!front", "front"),
        (r#"let abi: u8 = abi_for_profile(selected_profile); let alloc_status: u32 =
          |stage03_allocate|::allocate_selected_instructions(@workspace.selected_program, abi, @mutable
          workspace.bound_program); transition alloc_status != |bound_ir|::ALLOC_OK ||
          !workspace.bound_program.admitted {"#,
         "||", "&&"),
        (r#"let emitted: |stage04_emit|::EmittedNativeImage = |stage04_emit|::emit_bound_program_to_image(
          @workspace.bound_program, selected_profile,"#,
         "selected_profile", "other_profile"),
        (r#"transition !emitted.admitted || emitted.status != |stage04_emit|::EMIT_OK { true ->
          CanonicalNativeResult { admitted: false,"#,
         "!emitted", "emitted"),
        (r#"admitted: true, failed_stage: STAGE_NONE, status_code: |stage04_emit|::EMIT_OK, refusal_site: 0u64,
          entry_machine_id: input.entry_machine_id, machine_count: input.function_count,"#,
         "input.entry_machine_id", "0u64")])]
  if hosted then
    review root 167
      "source/subsystems/compiler/psi-to-code/driver/canonical_native_pipeline/psiart_to_canonical_native.omg" [
      ("machine arch_for_profile(", [
        (r#"match |target_profile_mod|::machine_model(target) == |target_profile_mod|::MACHINE_MODEL_REGISTER {"#,
         "REGISTER", "STACK"),
        ("_ -> 255u8 }, false -> 255u8",
         "255u8", "0u8")]),
      ("machine lower_one_scalar_op(", [
        ("|scalar_body|::is_trapping_binary(@op) -> {",
         "is_trapping_binary", "is_trapping_shift"),
        (r#"match op.constant <= 255 && dest_cursor < OP_CAPACITY && left_raw.found && right_raw.found &&
          is_supported_fixed_int(left_raw.scalar_type) && is_supported_fixed_int(right_raw.scalar_type) &&
          |scalar_body|::same_type(left_raw.scalar_type, op.result.scalar_type) { false ->
          failed_scalar_op(dest_cursor, next_temp_vreg),"#,
         "left_raw.found", "true"),
        (r#"trapping: |abstract_ir|::TrappingInteger { psi_operation: op.id, primitive: op.constant as u8,
          value_bits: left_raw.scalar_type.width, right_bits: right_raw.scalar_type.width, right_signed:
          right_raw.scalar_type.signed"#,
         "psi_operation: op.id", "psi_operation: 0")]),
      ("machine stack_words(", [
        (r#"profile != |target_profile_mod|::PROFILE_LINUX_X64 || params.length < 7u64 || first > params.length
          - 7u64 || count < 7 || count > 8 -> false, !word(params[first + 6].scalar_type) -> false, count == 7
          -> true, params.length < 8u64 || first > params.length - 8u64 -> false, _ -> word(params[first +
          7].scalar_type)"#,
         "count > 8", "count > 9")]),
      ("machine translate_machines(", [
        (r#"let bad_params: bool = (machine_summary.id == entry_machine_id && param_count != 0) || (param_count
          > max_reg_args_for_profile(profile) && !stack_words(profile, params, machine_param_base,
          param_count));"#,
         "!stack_words", "stack_words"),
        (r#"transition first_argument > argument_end || argument_end > arguments.length ||
          !machine_summary.body.ok || bad_params || unsupported_alpha || machine_param_base >
          params.length || param_count > params.length - machine_param_base || machine_op_base > ops.length ||
          machine_op_count > ops.length - machine_op_base || block_count == 0u64 || block_count >
          |abstract_ir|::MAX_ABSTRACT_BLOCKS - block_cursor || first_block > |scalar_body|::MAX_BLOCKS ||
          block_count > |scalar_body|::MAX_BLOCKS - first_block {"#,
         "|| unsupported_alpha", "|| false")]),
      ("public machine compile_psiart_v4_via_canonical_native_pipeline_with_limits(", [
        ("compile_with_inspection(artifact_bytes, load_limits, selected_profile, workspace, image_output, @mutable scratch)",
         "load_limits", "other_limits")]),
      ("public machine compile_with_inspection(", [
        (r#"transition target_arch == 255u8 || max_reg_args == 0u64 { true ->
          failed_bridge(BRIDGE_ERR_UNSUPPORTED_PROFILE, selected_profile as u64, selected_profile),"#,
         "||", "&&"),
        (r#"match |scalar_inspection|::inspect_program( artifact_bytes, load_limits,
          |target_profile_mod|::profile_target_name(selected_profile),"#,
         "artifact_bytes", "other_bytes"),
        ("@mutable workspace.arguments[..], true, scratch", "true", "false"),
        ("|scalar_inspection|::InspectionStatus::MissingEntry { fingerprint as _ } -> failed_bridge(BRIDGE_ERR_MISSING_ENTRY, 0u64, selected_profile),",
         "failed_bridge", "skip"),
        (r#"let m_idx: u64 = find_machine_index(@scratch.summary, id); transition m_idx >= 128u64 { true ->
          failed_bridge(BRIDGE_ERR_MISSING_ENTRY, id, selected_profile),"#,
         ">=", ">"),
        (r#"transition machine_count == 0u64 || machine_count > |abstract_ir|::MAX_ABSTRACT_FUNCTIONS { true ->
          failed_bridge(BRIDGE_ERR_UNSUPPORTED_SHAPE, machine_count, selected_profile),"#,
         "||", "&&"),
        ("transition !translated.ok { true -> failed_bridge(translated.error_code, translated.error_site, selected_profile),",
         "!translated", "translated"),
        (r#"mutable res: |driver|::CanonicalNativeResult = |driver|::run_canonical_native_pipeline(
          @workspace.input_program, selected_profile,"#,
         "selected_profile", "other_profile")])]
  else
    review root 167
      "source/subsystems/compiler/psi-to-code/driver/canonical_native_pipeline/psiart_to_canonical_native.omg" [
      ("machine arch_for_profile(", [
        (r#"match |target_profile_mod|::machine_model(target) == |target_profile_mod|::MACHINE_MODEL_REGISTER {"#,
         "REGISTER", "STACK"),
        ("_ -> 255u8 }, false -> 255u8",
         "255u8", "0u8")]),
      ("machine lower_one_scalar_op(", [
        ("|scalar_body|::is_trapping_binary(@op) -> {",
         "is_trapping_binary", "is_trapping_shift"),
        (r#"match op.constant <= 255 && dest_cursor < OP_CAPACITY && left_raw.found && right_raw.found &&
          is_supported_fixed_int(left_raw.scalar_type) && is_supported_fixed_int(right_raw.scalar_type) &&
          |scalar_body|::same_type(left_raw.scalar_type, op.result.scalar_type) { false ->
          failed_scalar_op(dest_cursor, next_temp_vreg),"#,
         "left_raw.found", "true"),
        (r#"trapping: |abstract_ir|::TrappingInteger { psi_operation: op.id, primitive: op.constant as u8,
          value_bits: left_raw.scalar_type.width, right_bits: right_raw.scalar_type.width, right_signed:
          right_raw.scalar_type.signed"#,
         "psi_operation: op.id", "psi_operation: 0")]),
      ("machine stack_words(", [
        (r#"profile != |target_profile_mod|::PROFILE_LINUX_X64 || params.length < 7u64 || first > params.length
          - 7u64 || count < 7 || count > 8 -> false, !word(params[first + 6].scalar_type) -> false, count == 7
          -> true, params.length < 8u64 || first > params.length - 8u64 -> false, _ -> word(params[first +
          7].scalar_type)"#,
         "count > 8", "count > 9")]),
      ("machine translate_machines(", [
        (r#"let bad_params: bool = (machine_summary.id == entry_machine_id && param_count != 0) || (param_count
          > max_reg_args_for_profile(profile) && !stack_words(profile, params, machine_param_base,
          param_count));"#,
         "!stack_words", "stack_words"),
        (r#"transition !machine_summary.body.ok || bad_params || unsupported_alpha || machine_param_base >
          params.length || param_count > params.length - machine_param_base || machine_op_base > ops.length ||
          machine_op_count > ops.length - machine_op_base || block_count == 0u64 || block_count >
          |abstract_ir|::MAX_ABSTRACT_BLOCKS - block_cursor || first_block > |scalar_body|::MAX_BLOCKS ||
          block_count > |scalar_body|::MAX_BLOCKS - first_block {"#,
         "|| unsupported_alpha", "|| false")]),
      ("public machine compile_psiart_v4_via_canonical_native_pipeline_with_limits(", [
        (r#"transition target_arch == 255u8 || max_reg_args == 0u64 { true ->
          failed_bridge(BRIDGE_ERR_UNSUPPORTED_PROFILE, selected_profile as u64, selected_profile),"#,
         "||", "&&"),
        (r#"match |scalar_inspection|::read_for_native_admission( artifact_bytes, load_limits,
          |target_profile_mod|::profile_target_name(selected_profile),"#,
         "artifact_bytes", "other_bytes"),
        (r#"let m_idx: u64 = find_machine_index(@summary, id); transition m_idx >= 128u64 { true ->
          failed_bridge(BRIDGE_ERR_MISSING_ENTRY, id, selected_profile),"#,
         ">=", ">"),
        (r#"transition machine_count == 0u64 || machine_count > |abstract_ir|::MAX_ABSTRACT_FUNCTIONS { true ->
          failed_bridge(BRIDGE_ERR_UNSUPPORTED_SHAPE, machine_count, selected_profile),"#,
         "||", "&&"),
        (r#"mutable res: |driver|::CanonicalNativeResult = |driver|::run_canonical_native_pipeline(
          @workspace.input_program, selected_profile,"#,
         "selected_profile", "other_profile")])]
  if hosted then
    review root 170
      "source/subsystems/compiler/psi-to-code/driver/canonical_native_pipeline/saved_psi_pipeline_test.omg" [
      ("machine compile(", [
        ("|bridge|::compile_psiart_v4_via_canonical_native_pipeline( @bufs.psiart_bytes[..length], target,",
         "length", "0"),
        ("image.admitted && image.failed_stage == |driver|::STAGE_NONE && image.target_profile == target",
         "image.admitted", "true"),
        ("image.encoded_instruction_count > 0 && image.text_byte_length > 0 && image.image_byte_length > 64",
         "> 64", "> 0")]),
      ("public machine test_runtime_calls_after_constant_and_missing_entry(", [
        ("bufs.publish_input.entry = |semantic_prefix|::CallableEntry::None;", "None", "Some"),
        ("!missing.admitted && missing.failed_stage == |bridge|::BRIDGE_STAGE_DECODE && missing.status_code == |bridge|::BRIDGE_ERR_MISSING_ENTRY",
         "!missing", "missing"),
        ("missing.image_byte_length == 0 && bufs.image_output[0] == 99", "== 0", "!= 0"),
        ("linux.machine_count == 2 && bufs.bridge_workspace.pipeline_workspace.bound_program.functions[0].has_calls",
         "has_calls", "unused"),
        ("windows.machine_count == 2 && windows.total_frame_bytes > linux.total_frame_bytes",
         ">", "<")])]
  else
    review root 169
      "source/subsystems/compiler/psi-to-code/driver/full_native_pipeline/full_native_pipeline.omg" [
      ("machine evaluate_selected_constant_step(", [
        (r#"workspace.domain_known_const[destination_domain] = left_known && right_known && folded.known;"#,
         "&& folded.known", "")]),
      ("    machine prepare_entry_function(", [
        (r#"match !return_lookup.found && blocks_end == blocks_start + 1u64 && blocks_start <
          |selected_ir|::MAX_SELECTED_BLOCKS &&
          workspace.selected_program.terminators[blocks_start].terminator_kind ==
          |selected_ir|::SEL_TERM_RETURN_UNIT { true -> { workspace.domain_known_const[0u64] = true;
          workspace.domain_const_value[0u64] = 0u64;"#,
         "SEL_TERM_RETURN_UNIT", "SEL_TERM_RETURN"),
        (r#"transition !built_templates.ok { true -> BridgePreparedPlan { ok: false, status_code: match
          workspace.domain_known_const[0u64] { true -> FULL_ERR_BRIDGE_CAPACITY, false ->
          FULL_ERR_BRIDGE_UNKNOWN_RETURN"#,
         "FULL_ERR_BRIDGE_UNKNOWN_RETURN", "FULL_OK"),
        (r#"evaluated_return_known: workspace.domain_known_const[0u64], evaluated_return_value:
          workspace.domain_const_value[0u64]"#,
         "workspace.domain_known_const[0u64]", "true")]),
      ("    machine build_body_templates(", [
        (r#"let scratch: TemplateBuildResult = match workspace.domain_known_const[0u64] { false ->
          TemplateBuildResult { ok: false, count: 0u64 }, true -> append_scratch_constants_loop(workspace,
          domain_count, 1u64, 0u64)"#,
         "ok: false", "ok: true")]),
      ("public machine compile_saved_psi_through_five_stages(", [
        ("match |scalar_inspection|::read_with_arguments( artifact_bytes, load_limits,",
         "read_with_arguments", "read_for_native_admission"),
        (r#"|scalar_inspection|::Inspection::RecordRefusal { reason as _ } -> fail_full_compile(
          PIPELINE_STAGE_DECODE_PSI, FULL_ERR_INVALID_PSI_ARTIFACT,"#,
         "fail_full_compile", "compile"),
        (r#"|scalar_inspection|::Inspection::Program { summary } -> match summary.entry {
          |semantic_prefix|::CallableEntry::Machine { id } -> { let lowered: PsiLowerStatus =
          lower_psi_program_to_admitted_input(@summary, contract.abstract_arch, id, workspace); match
          !lowered.ok {"#,
         "!lowered", "lowered")])]
  review root 173
    "source/subsystems/compiler/psi-to-code/driver/saved_psi_to_native/saved_psi_to_native.omg" [
    ("machine release_expired_slots(", [
      ("requires slot_limit <= value_live.length && slot_limit <= value_last_use.length",
       "value_last_use", "value_live")]),
    ("    machine release_loop(", [
      (r#"requires limit <= live.length && limit <= last_use.length && slot_index <= limit"#,
       "<= live", "< live")]),
    ("machine compute_value_last_use(", [
      ("&& operation_count <= operations.length - first_operation",
       "operations.length - first_operation", "operations.length")]),
    ("    machine scan_bindings(", [
      (r#"registers.length && limit <= types.length && limit <= live.length && entry_index <= limit"#,
       "<= live", "<= types")]),
    ("machine lower_x86_64_operation(", [
      (r#"&& slot_limit <= value_registers.length && slot_limit <= value_types.length && slot_limit <=
        value_live.length"#,
       "value_live", "value_types")]),
    ("machine lower_aarch64_operation(", [
      (r#"&& slot_limit <= value_registers.length && slot_limit <= value_types.length && slot_limit <=
        value_live.length"#,
       "value_live", "value_ids")]),
    ("public machine compile_saved_psi_to_native_executable(", [
      (r#"|native_artifact|::ARTIFACT_OK != 0u64 || budget.max_rewrites == 0u64 ||
        !|target_profile_mod|::profile_is_valid(selected_profile) || (!freestanding &&
        !native_profile_ready(selected_profile)) -> failed_image(COMPILE_ERR_UNSUPPORTED_TARGET,
        selected_profile),"#,
       "!|target_profile_mod|", "|target_profile_mod|"),
      (r#"match |scalar_inspection|::read_program( artifact_bytes, load_limits,
        |target_profile_mod|::profile_target_name(selected_profile),"#,
       "read_program", "read_for_native_admission"),
      (r#"|scalar_inspection|::Inspection::RecordRefusal { reason as _ } ->
        failed_image(COMPILE_ERR_INVALID_PSI_ARTIFACT, selected_profile),
        |scalar_inspection|::Inspection::MissingEntry { fingerprint as _ } ->
        failed_image(COMPILE_ERR_MISSING_ENTRY_MACHINE, selected_profile),
        |scalar_inspection|::Inspection::UnsupportedShape -> failed_image(COMPILE_ERR_UNSUPPORTED_PSI_SHAPE,
        selected_profile),"#,
       "failed_image", "emit_image"),
      (r#"match summary.entry { |semantic_prefix|::CallableEntry::Machine { id } -> lower_entry(@summary, id,
        selected_profile, workspace, image_output), _ -> failed_image(COMPILE_ERR_MISSING_ENTRY_MACHINE,
        selected_profile)"#,
       "@summary, id", "@summary, 0")]),
    ("    machine encode_wasm(", [
      (r#"block.first_op != 0u64 || block.op_count > 256u64 || block.op_count > operations.length -> 0u64,"#,
       "block.op_count > operations.length", "false")])]
  review root 175
    "source/subsystems/compiler/psi-to-code/driver/saved_psi_to_native/saved_psi_wasm.omg" [
    ("machine lower(", [
      (r#"requires index <= block.op_count && block.op_count <= operations.length && ops.length >= 5u64 &&
        block.op_count <= ops.length - 5u64 && depth <= index && depth <= stack.length"#,
       "ops.length >= 5u64", "ops.length >= 4u64"),
      (r#"match depth == 1u64 && stack.length >= 1u64 && stack[0u64] == value { false -> 0u64,"#,
       "== value", "!= value"),
      (r#"ops[index + 3u64] = |wasm|::wasm_op_simple(|wasm|::OP_UNREACHABLE); ops[index + 4u64] =
        |wasm|::wasm_op_simple(|wasm|::OP_END);"#,
       "OP_UNREACHABLE", "OP_RETURN"),
      ("op.kind == |scalar|::INTEGER_CONSTANT && depth < stack.length -> {",
       "depth <", "depth <=")])]
  review root 176
    "source/subsystems/compiler/psi-to-code/representations/abstract-operations/abstract_operation_program.omg" [
    ("public machine valid_trapping_binary(", [
      (r#"let signed: bool = result_type == SCALAR_TYPE_I32 || result_type == SCALAR_TYPE_I64; let wide: bool
        = result_type == SCALAR_TYPE_I64 || result_type == SCALAR_TYPE_U64; let shift: bool = site.primitive
        == TRAPPING_SHIFT_LEFT || site.primitive == TRAPPING_SHIFT_RIGHT;"#,
       "TRAPPING_SHIFT_RIGHT", "TRAPPING_ADD"),
      (r#"site.psi_operation != 0 && site.primitive >= TRAPPING_ADD && site.primitive <= TRAPPING_SHIFT_RIGHT
        && (signed || result_type == SCALAR_TYPE_U32 || result_type == SCALAR_TYPE_U64) && wide ==
        (site.value_bits == 64) && word(site.value_bits) && word(site.right_bits) && (shift ||
        (site.right_bits == site.value_bits && site.right_signed == signed))"#,
       "site.psi_operation != 0", "true")]),
    ("    machine word(", [
      ("bits == 8 || bits == 16 || bits == 32 || bits == 64",
       "16", "24")])]
  review root 177
    "source/subsystems/compiler/psi-to-code/targets/wasm/lowering/atomics_and_memory64.omg" [
    ("machine push_addr_const(", [
      (r#"match address <= 0xFFFFFFFFu64 { true -> push_op(out, state, wasm_op_u32(OP_I32_CONST, address as
        u32)), _ -> EmitStreamResult { ok: false, count: state.count }"#,
       "0xFFFFFFFFu64", "0x1FFFFFFFFu64")]),
    ("public machine emit_trap_if_unaligned(", [
      (r#"let mask: u64 = align_bytes - 1u64; match (align_bytes & mask) != 0u64 || (!is_memory64 &&
        align_bytes > 0xFFFFFFFFu64) { true -> EmitStreamResult { ok: false, count: start_count },"#,
       "!is_memory64", "is_memory64")])]
  review root 180
    "source/subsystems/compiler/psi-to-code/targets/wasm/binary/module_codec.omg" [
    ("public machine encode_wasm_limits(", [
      (r#"let invalid_shared: bool = limits.is_shared && !limits.has_max; let invalid_order: bool =
        limits.has_max && (limits.min > limits.max); let invalid_u32_range: bool = !limits.is_memory64 &&
        ((limits.min > 0xFFFFFFFFu64) || (limits.has_max && (limits.max > 0xFFFFFFFFu64))); match
        invalid_shared || invalid_order || invalid_u32_range {"#,
       "!limits.has_max", "limits.has_max")]),
    ("public machine encode_wasm_table_type(", [
      (r#"match !is_valid_ref_type(table_type.elem_type) || table_type.limits.is_shared ||
        table_type.limits.is_memory64 { true -> |leb|::EncodeResult { status: CODEC_ERR_INVALID_ENCODING,"#,
       "table_type.limits.is_shared", "false")]),
    ("public machine encode_wasm_global_type(", [
      (r#"match !is_valid_val_type(global_type.val_type) { true -> |leb|::EncodeResult { status:
        CODEC_ERR_INVALID_ENCODING,"#,
       "!is_valid_val_type", "is_valid_val_type")]),
    ("public machine encode_wasm_op(", [
      (r#"match (op.block_type != |am|::BLOCK_EMPTY) && !is_valid_val_type(op.block_type) {"#,
       "&&", "||")])]
  review root 181
    "source/subsystems/compiler/psi-to-code/targets/wasm/saved_psi_to_wasm.omg" [
    ("machine push_wasm_op(", [
      ("requires ops_cursor <= MAX_OPS_POOL && ops_pool.length >= MAX_OPS_POOL",
       ">=", "<")]),
    ("machine emit_subword_unsigned_mask_if_needed(", [
      ("requires ops_cursor <= MAX_OPS_POOL && ops_pool.length >= MAX_OPS_POOL",
       ">=", "<")]),
    ("    machine write_param_types(", [
      (r#"requires first_param <= MAX_PARAMETERS && param_count <= MAX_PARAMETERS - first_param && param_count
        <= boundary_params.length && param_offset <= param_count"#,
       "param_count <= boundary_params.length", "true")]),
    ("    machine append_temp_locals(", [
      (r#"requires start_cursor <= MAX_LOCALS_POOL && locals_buf.length >= MAX_LOCALS_POOL"#,
       ">=", "<=")]),
    ("public machine compile_saved_psi_to_wasm_module_with_export_name(", [
      (r#"transition export_name_bytes.length == 0u64 || export_name_bytes.length > 256u64 { true ->
        failed_module(WASM_COMPILE_ERR_INVALID_EXPORT_NAME, |validator|::VALIDATE_OK),"#,
       "||", "&&"),
      ("match |scalar_inspection|::read_with_arguments( artifact_bytes, load_limits,",
       "read_with_arguments", "read_for_native_admission"),
      (r#"|scalar_inspection|::Inspection::RecordRefusal { reason as _ } ->
        failed_module(WASM_COMPILE_ERR_INVALID_PSI_ARTIFACT, |validator|::VALIDATE_OK),
        |scalar_inspection|::Inspection::MissingEntry { fingerprint as _ } ->
        failed_module(WASM_COMPILE_ERR_MISSING_ENTRY_MACHINE, |validator|::VALIDATE_OK),
        |scalar_inspection|::Inspection::UnsupportedShape ->
        failed_module(WASM_COMPILE_ERR_UNSUPPORTED_PSI_SHAPE, |validator|::VALIDATE_OK),"#,
       "failed_module", "emit_module"),
      (r#"let entry_lookup: MachineLookup = find_entry_machine(@summary, id); transition !entry_lookup.found
        || entry_lookup.machine_index >= MAX_FUNCTIONS { true ->
        failed_module(WASM_COMPILE_ERR_MISSING_ENTRY_MACHINE, |validator|::VALIDATE_OK),"#,
       "!entry_lookup", "entry_lookup"),
      (r#"let lower_all: LowerFunctionResult = lower_all_machines_loop(@summary, summary.count, 0u64, 0u64,
        0u64, workspace); transition lower_all.status != WASM_COMPILE_OK { true ->
        failed_module(lower_all.status, lower_all.validator_status),"#,
       "!=", "=="),
      (r#"let scan_res: |validator|::SectionScanResult = |validator|::scan_wasm_sections( @wasm_output[..],
        encode_res.next_cursor ); transition scan_res.status != |validator|::VALIDATE_OK { true ->
        failed_module(WASM_COMPILE_ERR_CORE_VALIDATION_FAILED, scan_res.status),"#,
       "encode_res.next_cursor", "0"),
      ("entry_machine_id: id, entry_func_index: entry_func_index,",
       ": id", ": 0"),
      ("program_fingerprint: summary.identity.program_fingerprint",
       "summary.identity", "other.identity")]),
    ("public machine compile_saved_psi_to_wasm_component(", [
      (r#"let core_res: CompiledWasmModule = compile_saved_psi_to_wasm_module_with_export_name(
        artifact_bytes,"#,
       "artifact_bytes", "other_bytes")])]

private def references (root : System.FilePath) (hosted : Bool) : IO Unit := do
  review root 11
    "source-rust/subsystems/compiler/build/publication/output.rs" [
    ("    pub fn from_native(", [
      (r#"native_artifact::RequestedNativeArtifact::Alpha(artifact) => {
        CompileProduct::RetainedAlphaTape(Box::new(NativeProduct {"#,
       "RetainedAlphaTape", "RetainedPsi")]),
    ("    fn publish_native(", [
      (r#"if !components.is_empty() && self.retained_alpha_tape().is_some() { return Err("Alpha tapes cannot
        include linked components".into());"#,
       "!components", "components"),
      (r#"if let CompileProduct::RetainedAlphaTape(product) = self.product { let path =
        crate::publish_alpha_tape(&product.artifact, build_dir)?; self.product =
        CompileProduct::PublishedAlphaTape(product.published(path, ()));"#,
       "&product.artifact", "&old.artifact")])]
  review root 20
    "source-rust/subsystems/compiler/psi-to-code/driver/synchronization.rs" [
    ("pub(super) fn admit(", [
      (r#"let rejected = match engine { ExecutionEngine::Native =>
        terminal_codec::first_unreviewed_publication_row(module, root), ExecutionEngine::Psi =>
        terminal_codec::first_unreviewed_row(module, root),"#,
       "first_unreviewed_publication_row", "first_unreviewed_row"),
      ("if let Some((machine, tag)) = rejected { return Err(vec![",
       "Err", "Ok")])]
  review root 39
    "source-rust/subsystems/compiler/psi/artifact/declaration-encoding/src/access/mode.rs" [
    ("pub fn decode_structural_access_tag(", [
      (r#"2 => Ok(StructuralAccess::SharedBorrow), 3 => Ok(StructuralAccess::MutableBorrow),"#,
       "SharedBorrow", "MutableBorrow")])]
  review root 76
    "source-rust/subsystems/compiler/psi/artifact/wire/src/codecs/structural_wire/structural_field_wire.rs" [
    ("wire_enum! {", [
      (r#"1 => BorrowedView { access: OptionalAccess }, 2 => BoundedOwned { capacity: U64 }, 3 => BoundedView
        { access: OptionalAccess, capacity: U64 },"#,
       "BorrowedView { access: OptionalAccess }", "BorrowedView { capacity: U64 }")])]
  review root 79
    "source-rust/subsystems/compiler/psi/artifact/wire/src/codecs/structural_wire/structural_signature_wire.rs" [
    ("pub(crate) fn decode_optional_structural_access(", [
      ("0 => Ok(None), tag => Ok(Some(decode_structural_access_tag(tag)?)),",
       "decode_structural_access_tag", "default_access")])]
  review root 80
    "source-rust/subsystems/compiler/psi/artifact/wire/src/codecs/structural_wire/structural_type_wire.rs" [
    ("pub(crate) fn decode_structural_type(", [
      ("4 => StructuralTypeShape::ByteSequence(Carrier::read(reader)?),",
       "Carrier::read(reader)?", "Default::default()")])]
  review root 82
    "source-rust/subsystems/compiler/psi/artifact/wire/src/codecs/wire_fields.rs" [
    ("impl Field<Option<terminal_psi::StructuralAccess>> for OptionalAccess {", [
      (r#"fn read(reader: &mut Reader<'_>) -> Result<Option<terminal_psi::StructuralAccess>, CodecError> {
        super::super::structural_signature_wire::decode_optional_structural_access(reader)"#,
       "decode_optional_structural_access", "decode_structural_access")])]
  review root 90
    "source-rust/subsystems/compiler/psi/artifact/wire/src/verification/obligation_evidence.rs" [
    ("pub fn decode_operation_evidence(", [
      (r#"machine: reader.id("operation evidence machine")?, obligation: reader.id("operation evidence
        obligation")?, goal: decode_proposition(reader)?, assumptions:
        read_operation_evidence_hypotheses(reader)?, axioms: read_operation_evidence_hypotheses(reader)?,
        proof_evidence: ProofEvidence::read(reader)?, fingerprint: reader.array()?,"#,
       "goal: decode_proposition(reader)?", "goal: Proposition::Truth")]),
    ("    fn validate_at(", [
      (r#"if goal.site != site || !machine.names_one_site(site) || goal.proposition.as_ref() !=
        Some(&seal.goal) || !intact { return Err(mismatch());"#,
       "!intact", "intact")])]
  if hosted then
    review root 187
      "source/subsystems/compiler/psi/artifact/codec/inspection/inspection_records.omg" [
      ("public machine valid_goals(", [
        ("sites.ambiguous || sites.matched != layout.seal_count -> false,",
         "sites.ambiguous", "false")]),
      ("    machine verify(", [
        (r#"link.site.operation == 0 -> verify(section, links, expected, index + 1),
          !|integer|::encode_goal(expected, link.site) -> false,"#,
         "!|integer|", "|integer|"),
        (r#"link.fingerprint_start > section.length || section.length - link.fingerprint_start < 32 -> false,
          offset > link.fingerprint_start || n > link.fingerprint_start - offset || n > expected.bytes.length -> false,
          !same(@section[offset..offset + n], @expected.bytes[..n], 0) -> false, _ -> verify(section, links,
          expected, index + 1)"#,
         "!same", "same")])]
  else
    review root 187
      "source/subsystems/compiler/psi/artifact/codec/inspection/inspection_records.omg" [
      ("public machine valid_goals(", [
        ("sites.ambiguous || sites.matched != layout.seal_count -> false,",
         "sites.ambiguous", "false")]),
      ("    machine verify(", [
        (r#"link.site.operation == 0 -> verify(section, links, expected, index + 1),
          !|integer|::encode_goal(expected, link.site) -> false,"#,
         "!|integer|", "|integer|"),
        (r#"offset > section.length || n > section.length - offset || n > expected.bytes.length -> false,
          !same(@section[offset..offset + n], @expected.bytes[..n], 0) -> false, _ -> verify(section, links,
          expected, index + 1)"#,
         "!same", "same")])]
  review root 189
    "source/subsystems/compiler/psi/artifact/codec/inspection/module_psi_report.omg" [
    ("public machine synchronization_free(", [
      ("matches_sync_obligation_count(semantic, summary, tables, 0)",
       "tables, 0", "tables, 1")]),
    ("public machine matches_sync_obligation_count(", [
      (r#"observe_global_sync_rows(summary, machines, @mutable stats, @mutable unused[..0u64],
        |machine_body|::SYNC_SCAN_STATS);"#,
       "observe_global_sync_rows", "ignore_global_sync_rows"),
      (r#"scan_machines_sync(semantic, machines, false, |machine_body|::SYNC_SCAN_STATS, @mutable stats,
        @mutable unused[..0u64], 0u64); stats.out_ok && stats.rows > 0u64 && stats.obligations ==
        expected_calls && stats.has_slots == (expected_calls != 0)"#,
       "stats.obligations == expected_calls", "true")])]
  review root 271
    "source/subsystems/compiler/psi/artifact/wire/codecs/structural/field_wire/structural_field_wire.omg" [
    ("public machine encode_byte_sequence_carrier(", [
      (r#"match carrier.tag == TAG_CARRIER_BORROWED_VIEW { true -> match carrier.access >
        TAG_ACCESS_WRITE_ONLY_BORROW {"#,
       "TAG_CARRIER_BORROWED_VIEW", "TAG_CARRIER_BOUNDED_VIEW"),
      (r#"let r0: WireCursor = write_u8(buf, offset, TAG_CARRIER_BORROWED_VIEW); match r0.code == OK { false
        -> r0, true -> write_u8(buf, r0.offset, carrier.access)"#,
       "carrier.access", "0")]),
    ("public machine decode_byte_sequence_carrier(", [
      (r#"match r0.value == TAG_CARRIER_BORROWED_VIEW { true -> { let r1: ReadU8 = read_u8(buf, r0.offset);"#,
       "r0.offset", "offset")])]
  review root 272
    "source/subsystems/compiler/psi/artifact/wire/codecs/structural/type_wire/structural_type_wire.omg" []
  review root 273
    "source/subsystems/compiler/psi/semantics/scalars/proof-bearing-scalar/proof_bearing_scalar.omg" [
    ("public machine trapping_row(", [
      (r#"operation == TRAP_ADD -> TAG_EXACT_ADD,
        operation == TRAP_SUB -> TAG_EXACT_SUB,
        operation == TRAP_MUL -> TAG_EXACT_MUL,
        operation == TRAP_DIV -> TAG_EXACT_DIV,
        operation == TRAP_REM -> TAG_EXACT_REM,
        operation == TRAP_SHL -> TAG_EXACT_SHL,
        operation == TRAP_SHR -> TAG_EXACT_SHR,
        operation == TRAP_CONVERT -> TAG_INTEGER_EXACT_CAST,
        _ -> TAG_NONE"#, "TAG_INTEGER_EXACT_CAST", "TAG_EXACT_ADD"),
      ("row_for_tag(exact)", "exact", "operation")])]

def main (args : List String) : IO Unit := do
  let hosted := args.head? == some "--hosted"
  let [dir] := (if hosted then args.drop 1 else args) | throw (IO.userError "Expected Omega root")
  let root := System.FilePath.mk dir
  codec root hosted
  codegen root hosted
  references root hosted
