import PsiCliPlaces

-- The independent inventory binds whole files. These controls make the
-- exact obligations of the prefix and resident models explicit as well.
private def require (root : System.FilePath) (name : String) (sites : List (String × String)) :
    IO Nat := do
  let lines := ((← IO.FS.readFile (root / name)).splitOn "\n").map fun l => l.trimAscii.toString
  let text := String.intercalate " " (lines.filter fun l => !l.isEmpty && !l.startsWith "//")
  let accepts := fun (s : String) => sites.all fun (needle,_) => (s.splitOn needle).length == 2
  unless accepts text do
    for (needle,_) in sites do
      unless (text.splitOn needle).length == 2 do
        throw (IO.userError s!"Unreviewed {name}: {needle}")
  for (needle,edit) in sites do
    if accepts (text.replace needle edit) then throw (IO.userError s!"Ineffective storage edit: {needle}")
  return sites.length

private def places (src : System.FilePath) : IO Nat := do
  let stage := src / "subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/production"
  let runtime := src / "subsystems/interpreter"
  let mut n ← require stage "field_projection.omg" [
    ("remaining > path.segments.length || at >= input.path_segs.length -> false,", ""),
    ("input.path_segs[at] = path.segments[remaining - 1]; input.path_seg_count = at + 1; append_path(path, input, remaining - 1, omit_leaf)",
      "input.path_segs[at] = path.segments[0];"),
    ("!nominal(@typed.pool, ty) || ty != program.insts[source - 1].type_id || key >= map.ids.length || map.ids[key] == 0 -> invalid,", ""),
    ("!valid || root >= slot || root >= values.length || count > 16 -> invalid,", ""),
    ("first > |codec|::CANONICAL_MAX_PATH_SEGS || count > |codec|::CANONICAL_MAX_PATH_SEGS - first -> invalid,", ""),
    ("access == |tags|::ACCESS_MUTABLE_BORROW && !writable(typed, program.locals[local - 1]) -> invalid,", ""),
    ("!append_path(@path, input, count, false) -> invalid, _ -> Place { id: place, storage: map.ids[key], access: access, first_seg: first as u32, seg_count: count as u32",
      "_ -> Place { id: place, storage: 0, access: access, first_seg: 0, seg_count: 0"),
    ("true -> |types|::type_data_b(@typed.pool, local.type_id) == |types|::REF_ACCESS_MUTABLE, false -> local.is_mutable",
      "true -> true, false -> true")]
  n := n + (← require stage "storage_types.omg" [
    ("ty == 0 || ty > map.ids.length -> Declaration::Unsupported, map.ids[ty - 1] != 0 -> Declaration::Ready { id: map.ids[ty - 1] },",
      "ty == 0 -> Declaration::Ready { id: 1 },"),
    ("resolved.symbol_parent[index] != owner || resolved.symbol_kind[index] != |resolved_table|::KIND_FIELD || typed.sym_types[index] != field.type_id -> Declaration::Unsupported,", ""),
    ("resolved.symbol_kind[slot] != |resolved_table|::KIND_DOMAIN || resolved.symbol_parent[slot] != resolved.symbol_parent[record] -> 0,", ""),
    ("!|resolved_table|::contract_module(resolved, resolved.symbol_parent[slot]) -> 0, _ -> typed.domain_predicates[slot].byte_mask", "_ -> 255"),
    ("let domain: u32 = typed.byte_field_domains[index]; let bits: u8 = byte_predicate(resolved, typed, owner, domain);", ""),
    ("domain != 0 && (!|field_wire|::is_valid_nonempty_predicate_bits(bits) || !|views|::shared_bytes(@typed.pool, applied) || child == 0 || input.structural_types[child - 1].shape_tag != |type_wire|::TAG_BYTE_SEQUENCE) -> Declaration::Unsupported,", ""),
    ("inline && bits != 0 -> |field_wire|::FieldType::PredicateByteSequence { value: |field_wire|::PredicateByteSeqRecord { carrier: |canonical_publish|::borrowed_byte_carrier(|declaration|::ACCESS_SHARED_BORROW), predicate_bits: bits", ""),
    ("field.type_id != applied && !|applications|::direct_argument(resolved, typed, application.receiver, field.type_id, applied) -> Declaration::Unsupported,", ""),
    ("view && (application.owner == 0 || resolved.stored_view_owner[index] != application.owner) -> Declaration::Unsupported,", ""),
    ("name.len == 0 || child > input.structural_type_count || child > input.structural_types.length -> Declaration::Unsupported,", ""),
    ("child == 0 && fixed_storage_scalar(applied) == |typed_table|::TYPE_NONE -> Declaration::Unsupported,", "")])
  let retirement := [("cells","cells"),("cases","cases"),("views","byte_fields")].flatMap fun (name,array) => [
    ("transition row.root_id == root && has_prefix(row.path, prefix) { true -> match replace { false -> false, true -> prepare_" ++
      name ++ "(vm, root, prefix, replace, cursor + 1, kept, count)", "transition true { true -> true"),
    ("vm." ++ array ++ "[kept] = row;", ""),
    ("prepare_" ++ name ++ "(vm, root, prefix, replace, cursor + 1, kept + 1, count)", "true")]
  n := n + (← require runtime "memory/storage.omg" (retirement ++ [
    ("transition found.found && found.index < MAX_LEAF_CELLS && vm.cells[found.index].opaque_identity == 0 {", "transition found.found {"),
    ("found.found && (found.index >= MAX_LEAF_CELLS || leaf.opaque_identity != 0 || vm.cells[found.index].opaque_identity != 0) -> false,", ""),
    ("place_id == 0 || type_id == 0 || identity == 0 || frame_get_place(vm, place_id).found -> false,", ""),
    ("previous == |bs_store|::U64_MAX_VALUE || count >= MAX_LEAF_CELLS -> false,", ""),
    ("vm.cells[found.index].opaque_type == binding.type_id { true -> vm.cells[found.index].opaque_identity,", "true { true -> 1,"),
    ("(destination.len as u64) + ((path.len as u64) -| (source.len as u64)) <= MAX_PATH_DEPTH", "true"),
    ("src_root == dst_root && path_equal(src_prefix, dst_prefix) -> replace,", "src_root == dst_root -> true,"),
    ("src_root == dst_root && (has_prefix(src_prefix, dst_prefix) || has_prefix(dst_prefix, src_prefix)) -> false,", ""),
    ("prepare_cells(vm, dst_root, dst_prefix, replace, 0, 0, cells) && prepare_cases(vm, dst_root, dst_prefix, replace, 0, 0, cases) && prepare_views( vm, dst_root, dst_prefix, replace, 0, 0, views ) && copy_payload(vm, src_root, src_prefix, dst_root, dst_prefix)", "true"),
    ("mutable copy: LeafCell = cell; copy.root_id = dst_root; copy.path = path_append_suffix_loop(dst_prefix, cell.path, plen); match fits_at_destination(cell.path, src_prefix, dst_prefix) && write_leaf(vm, copy) { false -> false,",
      "match write_leaf(vm, cell) { false -> true,"),
    ("fits_at_destination(entry.path, src_prefix, dst_prefix) && case_set(vm, dst_root, new_path, entry.case_id)", "true"),
    ("fits_at_destination(entry.path, src_prefix, dst_prefix) && byte_field_set(vm, dst_root, target_path, entry.binding)", "true")]))
  n := n + (← require runtime "engine.omg" [
    ("let complete: bool = (parent.len as u64) == depth && (fid.value == 0 || target.len > parent.len);", "let complete: bool = true;"),
    ("match complete && |st|::store_payload(vm, sa.binding.root_id, sa.binding.path, pl.binding.root_id, target, replace) { true -> cont_op(), false -> yield_op(RunEvent::Malformed { code: 89u8 }) }",
      "cont_op()")])
  return n

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "Expected Omega root")
  let root := System.FilePath.mk dir / "source-rust/subsystems/interpreter"
  let memory := root / "memory/primitives"
  let mut n ← require root "embedding/boundary_values/values.rs" [
    ("if rows.len() <= path.len() { return rows .keys() .any(|key| key.opaque_identity == opaque_identity && path.starts_with(&key.path)); }",
      "if rows.len() <= path.len() { return false; }"),
    ("let mut prefix = Self { opaque_identity, path: path.to_vec(), }; loop { if rows.contains_key(&prefix) { return true; } if prefix.path.pop().is_none() { return false; } }",
      "return rows.contains_key(&Self { opaque_identity, path: path.to_vec() });")]
  n := n + (← require memory "primitive_storage/access.rs" [
    ("if StructuralRuntimePlace::has_prefix_in( self.structural_byte_storage.as_map(), view.opaque_identity, &view.path, ) { return Err(malformed()); }",
      "if false { return Err(malformed()); }")])
  n := n + (← require root "instructions/structural/establishment.rs" [
    ("if !self.ensure_scalar_field_cell(field)? { return Ok(None); } Ok(self.structural_scalar_fields.get_mut(field))",
      "Ok(self.structural_scalar_fields.get_mut(field))"),
    ("self.materialize_zeroed_overlay(field)?; if !self.structural_scalar_fields.contains_key(field) {",
      "if true {"),
    ("field, )? else { return Ok(false); }; let value = TerminalScalarValue::zero(scalar).ok_or(malformed())?; self.structural_scalar_fields.insert_cell( field.clone(), crate::storage::scalar_storage::ScalarCell::Local(value), )?; } Ok(true)",
      "field, )? else { return Ok(true); }; Ok(true)")])
  n := n + (← require memory "primitive_storage/operations.rs" [
    ("if !self.ensure_scalar_field_cell(&field)? { return Err(TerminalInterpretError::StructuralScalarFieldMissing { source: destination, field: field.field, }); } self.structural_scalar_fields .write_existing(&field, scalar)?;",
      "self.structural_scalar_fields.insert(field, scalar)?;")])
  n := n + (← require memory "scalar_storage.rs" [
    ("self.rows.get_mut(key).ok_or(malformed())?.write(value)", "Ok(())"),
    ("Self::Local(previous) => *previous = value, Self::Resident { scalar_type, backing, } => {",
      "Self::Local(previous) => *previous = value, Self::Resident { .. } => return Ok(()),"),
    ("self.may_have_residents && !self.rows.is_empty()", "false"),
    ("self.may_have_residents |= matches!(cell, ScalarCell::Resident { .. });", ""),
    ("let cell = self.rows.get_mut(key)?; self.may_have_residents = true; Some(cell)", "self.rows.get_mut(key)"),
    ("rows: self.rows.take(), may_have_residents: std::mem::take(&mut self.may_have_residents),",
      "rows: self.rows.take(), may_have_residents: false,"),
    ("self.may_have_residents |= other.may_have_residents; self.rows.append(&mut other.rows)?; other.may_have_residents = false;",
      "self.rows.append(&mut other.rows)?;"),
    ("resident.write(value)?; staged.may_have_residents = true; staged.rows.insert(key, resident)?;",
      "staged.rows.insert(key, resident)?;")])
  let edits ← places (System.FilePath.mk dir / "source")
  IO.println s!"Checked lowering and self-host payload copies. Refused {edits} changes."
  IO.println s!"Checked both prefix searches, local stores and resident transfers. Refused {n} changes."
