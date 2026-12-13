import PsiNativeInput

open Omega.Synchronization.Compiler.NativeInput

-- Check the reviewed discriminator on all byte values. The surrounding
-- scan and both call sites are pinned separately for source review.
private def read (source : String) : Option UInt8 := do
  let [_, body] := source.splitOn "\nfn reviewed(row: SynchronizationRow) -> bool {\n    match row {\n        SynchronizationRow::Other(" | none
  let [number, _] := body.splitOn ") => true,\n        SynchronizationRow::MayBlock => true,\n        SynchronizationRow::Atomic(_) => true,\n        SynchronizationRow::CatalogCall => true,\n        SynchronizationRow::BoundaryCall(_) => true,\n        SynchronizationRow::ProcessExit(_) => true,\n        SynchronizationRow::Other(_) => false,\n    }\n}\n" | none
  let n ← number.toNat?
  guard (n < 256 && toString n == number)
  return n.toUInt8

-- Require typed origin, legal ordering and the same per-event tags as
-- the serial proof. A fence and a malformed event stay outside this set.
private def unique (source fragment : String) : Bool :=
  (source.splitOn fragment).length == 2

private def accessTable (source : String) : Bool :=
  let patterns := r#"            Self::Atomic(event) => match event {
                AtomicAccessEvent::Load { .. } => "# ++ toString (tag (.atomic .load)) ++ r#",
                AtomicAccessEvent::Store { .. } => "# ++ toString (tag (.atomic .store)) ++ r#",
                AtomicAccessEvent::Swap { .. } => "# ++ toString (tag (.atomic .swap)) ++ r#",
                AtomicAccessEvent::CompareExchange { .. }
                | AtomicAccessEvent::CompareExchangeOnce { .. } => "# ++ toString (tag (.atomic .compare)) ++ r#",
                AtomicAccessEvent::ReadModifyWrite { .. } => "# ++ toString (tag (.atomic .modify)) ++ r#",
            },
"#
  tag (.atomic .compare) == tag (.atomic .once) &&
    unique source patterns &&
    unique source r#"    SynchronizationRow::Other(match kind {
        AtomicAccess { event, .. } if event.ordering_is_legal() => {
            return SynchronizationRow::Atomic(*event);
        }
        AtomicAccess { .. } => 255,
        AtomicFence { .. } => 76,
"#

private def catalogTable (source : String) : Bool :=
  unique source ("Self::CatalogCall => " ++ toString (tag .catalogCall) ++ ",") &&
  unique source "CallMachine { .. } => return SynchronizationRow::CatalogCall," &&
  unique source r#"    let local = std::cell::LazyCell::new(|| {
        let ids: std::collections::BTreeSet<_> = module.machines.iter().map(|m| m.id).collect();
        let descriptors = &execution.callables.descriptors;
        !descriptors.is_empty() && descriptors.iter().all(|d| ids.contains(&d.machine))
    });
"# &&
  unique source r#"                let row = operation(&op.kind);
                emit(if row == CatalogCall && !*local {
                    Other(111)
                } else {
                    row
                });
"#

-- A source tripwire for the runtime check before the first observation.
-- The projection and backing implementation are separately pinned.
private def checkedSlot (source : String) : Bool :=
  unique source r#"        let (storage, scalar_type) = self.atomic_cell_storage(&parent, view, endpoint)?;
        let cell =
            semantic_vocabulary::AtomicCellType::from_scalar(scalar_type).ok_or(malformed())?;
        if !event.supports_cell(cell) {
            return Err(malformed());
        }
        // Resolve aliases first. A resident scalar can invoke host code even
        // on a read. Check the exact cell before observing or staging a write.
        use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
        use crate::storage::scalar_storage::ScalarCell;
        let backing = match &storage.endpoint {
            PrimitiveStorageEndpoint::Scalar(home) => self.primitive_cell(home)?,
            PrimitiveStorageEndpoint::ScalarField(field) => {
                self.materialize_zeroed_overlay(field)?;
                self.scalar_field_cell(field)?
            }
            _ => return Err(malformed()),
        };
        if !matches!(backing, Some(ScalarCell::Local(_))) {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "atomic access requires a local scalar cell",
            ));
        }
"#

def main (args : List String) : IO Unit := do
  let [path, execution] := args | throw (IO.userError "Expected the Rust native discriminator")
  let source ← IO.FS.readFile path
  unless accessTable source && catalogTable source && checkedSlot (← IO.FS.readFile execution) do
    throw (IO.userError "Unexpected Rust native input or interpreter access guard")
  let some permitted := read source
    | throw (IO.userError "Unexpected Rust native syntax")
  for n in [:256] do
    unless (permitted == n.toUInt8) == reviewed (.other n.toUInt8) do
      throw (IO.userError "Unreviewed Rust native input")
  IO.println "Reviewed the native input rule for all 256 ordinary tags and typed alternatives including catalog calls and six atomic event forms."
