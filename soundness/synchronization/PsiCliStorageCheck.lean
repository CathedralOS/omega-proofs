import PsiCliStorage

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
  IO.println s!"Checked both prefix searches, local stores and resident transfers. Refused {n} changes."
