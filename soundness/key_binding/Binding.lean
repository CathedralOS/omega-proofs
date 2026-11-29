import Framing

namespace Omega.KeyBinding
open Omega.KeyTable Omega.KeyFraming

def structuralRead {codec : RowCodec P Bytes} (pr : Prefix codec) (api : Arena P A K)
    (start : A) (bytes : Bytes) : Option (Statement (Tree P)) := do
  let (arity,arena,handles,fields) ← readEnvelope pr api start bytes
  let trees ← handles.mapM (api.meaning arena)
  resolve arity fields (fun w => trees[w.val]?)

private theorem read_handles {api : Arena P A K} {a : A} {hs : List K} {ts : List (Tree P)}
    (h : Rel api a hs ts) : hs.mapM (api.meaning a) = some ts := by
  induction h with
  | nil => rfl
  | cons root _ ih => simp [List.mapM_cons,root,ih]

/-- Any representable writer trace determines one partial structural read, even when an ordinal is invalid. -/
theorem read_after_write {codec : RowCodec P Bytes} (pr : Prefix codec) (api : Arena P A K)
    (start : A) (e : Encoding P) (order : Ordered codec e.rows) (room : e.rows.length ≤ api.room start) :
    structuralRead pr api start e.bytes = e.statement := by
  obtain ⟨a,hs,ok,rel⟩ := envelope_decodes pr api start order e.fits room e.arity e.fields
  change readEnvelope pr api start e.bytes = _ at ok
  simp only [structuralRead,ok,Option.bind_eq_bind,Option.bind_some,read_handles rel]
  rfl

def carrier (j : Statement α) : Statement α :=
  (j.1,j.2.1,j.2.2.1,j.2.2.2.2,j.2.2.2.2)

theorem carrier_fields (j k : Statement α) : carrier j = carrier k ↔
    j.1=k.1 ∧ j.2.1=k.2.1 ∧ j.2.2.1=k.2.2.1 ∧ j.2.2.2.2=k.2.2.2.2 := by
  simp [carrier]

/-- Verus may project structural trees into its interpreter's handle-independent semantic tokens. -/
def project (denote : α → β) (j : Statement α) : Statement β :=
  let declaration := fun (d : Decl α) => (d.1,denote d.2.1,d.2.2.1.map denote,d.2.2.2)
  (j.1,j.2.1.map declaration,j.2.2.1.map denote,denote j.2.2.2.1,denote j.2.2.2.2)

theorem project_carrier (denote : α → β) (j : Statement α) :
    project denote (carrier j) = carrier (project denote j) := rfl

def carrierInputs (fields : Trailer α) : Trailer α :=
  (fields.1,fields.2.1,fields.2.2.2,fields.2.2.2)

def sourceValue (arity : Word) (fields : Trailer α) (value : α → β) : Statement β :=
  (arity,fields.1.val.map (mapDecl value),fields.2.1.val.map value,value fields.2.2.1,value fields.2.2.2)

/-- Run the table writer on the projected source handles and frame exactly its assigned row numbers.
    Only the retained roots must be live and acyclic; the witness itself can have no emitted row. -/
theorem projected_success [DecidableEq H] (codec : CheckedRows P) (get : H → Node P H)
    (src : H → Tree P) (slots : LiveSlots H)
    (structural : ∀ h, src h = .node (get h).payload ((get h).children.map src))
    (legal : ∀ h, codec.legal (get h).payload (get h).children.length)
    (arity : Word) (fields : Trailer H)
    (dag : ∀ h ∈ roots (carrierInputs fields), Acc (fun k p => k ∈ (get p).children) h)
    (api : Arena P A K) (denote : Tree P → β) :
    ∃ s, ∃ e : Encoding P,
      Runs (advance codec.codec get src) (emptyWriter,(roots (carrierInputs fields)).map Step.visit) (s,[]) ∧
      e.rows = s.rows ∧ e.arity = arity ∧
      e.fields = mapFields (fun h => ⟨((s.byHandle h).getD 0) % 2^32,Nat.mod_lt _ (by decide)⟩) (carrierInputs fields) ∧
      ∀ start : A, e.rows.length ≤ api.room start →
        (structuralRead codec.prefixReader api start e.bytes).map (project denote) =
          some (carrier (project denote (sourceValue arity fields src))) := by
  obtain ⟨s,e,run,table,levels,selected,order,_,statement⟩ :=
    write_statement codec get src slots structural legal arity (carrierInputs fields) dag
  refine ⟨s,e,run,table,levels,selected,?_⟩
  intro start room
  rw [read_after_write codec.prefixReader api start e order room,statement]
  rfl

#print axioms read_after_write
#print axioms projected_success
end Omega.KeyBinding
