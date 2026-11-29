import ReturnRules
import CallChildren

namespace Omega.Strengthening.Runtime.TypedReturns
open ArenaGrants StoredGraph CacheScope.Session ReturnSequence

def fresh (ds : List DeclarationEntry) (table : Omega.DriverFlow.Handles.Table Key) (r : Row) :=
  ReturnRules.verify r.read ds table r.term r.result r.children

def snapshot (final : Rows) (r : Row) :=
  decide (final.take r.rows.length = r.rows) &&
    (reindex r.read (r.rows.map Prod.fst)).isSome

-- At a store, reconstruct the declaration type from its local heap or
-- derive the product sort from the two direct children. A later hit uses
-- the type proved for the same scope and handle at its preceding store.
theorem checked_types {records : List Row} {final : Rows} {ids : List Key}
    {v : View ids} {ds : List (DeclRow (Fin ids.length))} {declarations : List DeclarationEntry}
    (view : reindex (reader final) ids = some v)
    (signatureRows : projectDeclarations v declarations = some ds)
    (snapshots : records.all (snapshot final) = true)
    (checked : check (fresh declarations) final records = true)
    (r : Row) (seen : r ∈ records) :
    Uniform r.read (signature (v.graph ds)) r.term r.result ∧
    Uniform (reader final) (signature (v.graph ds)) r.term r.result := by
  apply check_sound (fresh := fresh declarations) _ checked r seen
  intro table row member _ _ typed valid
  have facts := List.all_eq_true.mp snapshots row member
  simp only [snapshot,Bool.and_eq_true,decide_eq_true_eq] at facts
  obtain ⟨prefixEq,indexed⟩ := facts
  obtain ⟨localView,localRows⟩ := Option.isSome_iff_exists.mp indexed
  exact ReturnRules.verified
    (ReturnRules.snapshot_declarations localRows (Reader.rows_kept prefixEq) view signatureRows)
    typed valid

end Omega.Strengthening.Runtime.TypedReturns
