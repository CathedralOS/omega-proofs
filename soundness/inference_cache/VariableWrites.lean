import VariableLift
import SessionBindings

namespace Omega.Strengthening.Runtime.VariableWrites
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles

-- Rust stores the oldest binding first. After reversing once, index zero
-- selects the type stored immediately before the newest binder was introduced.
inductive Stack (read : Reader) : List Key → Locals → Prop where
  | empty : Stack read [] ⟨0,.empty⟩
  | extend {ctx : Locals} {A : Tm ctx.depth} : Stack read keys ctx → Reads read h (erase A) →
      Stack read (h::keys) ⟨_,.ext ctx.ctx A⟩

theorem stored_stack {read : Reader} {v : View ids} (live : reindex read ids = some v)
    (ds : List (DeclRow (Fin ids.length))) (hs : List (Fin ids.length))
    (ok : readBindings (v.graph ds) hs = some ctx) :
    Stack read (hs.map (fun i => ids[i.val])).reverse ctx := by
  obtain ⟨newest,rfl⟩ : ∃ newest, hs = newest.reverse := ⟨hs.reverse, by simp⟩
  induction newest generalizing ctx with
  | nil =>
    cases ok
    exact .empty
  | cons h hs ih =>
    rw [List.reverse_cons,read_bindings_snoc] at ok
    cases old : readBindings (v.graph ds) hs.reverse with
    | none => simp [old] at ok
    | some prior =>
      cases binding : readTerm (v.graph ds) ids.length prior.depth h with
      | none => simp [old,binding] at ok
      | some A =>
        simp [old,binding] at ok
        cases ok
        simpa using Stack.extend (ih old) ((physical_readback live ds ..).mpr binding)

private theorem selected {read : Reader} {ctx : Locals} (stack : Stack read ks ctx)
    (hit : ks[index]? = some h) :
    ∃ (i : Fin ctx.depth) (m : Nat) (A : Tm m) (r : Ren m ctx.depth),
      i.val = index ∧ BindingSlot ctx.ctx i A r ∧ Reads read h (erase A) := by
  induction stack generalizing index with
  | empty => simp at hit
  | extend prev annotation ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
      subst h
      exact ⟨0,_,_,Fin.succ,rfl,.here ..,annotation⟩
    | succ j =>
      obtain ⟨i,m,T,r,index,slot,original⟩ := ih (by simpa using hit)
      exact ⟨i.succ,m,T,Fin.succ ∘ r,congrArg Nat.succ index,.older _ slot,original⟩

-- These are the two reads at the writer: the selected stored annotation at entry
-- and the handle returned by physical leaf inference in its extended heap.
def checked (entry final : Reader) (index : Nat) (stored out : Key) (raw : Tree) : Bool :=
  BetaReadback.follows entry stored raw &&
  BetaReadback.follows final out (returnedTree index raw)

theorem row_from_end {keys : List α} (bound : index < keys.length) :
    keys.reverse[index]? = keys[keys.length-1-index]? := by
  simp [bound]

structure Return (session : Reader) (index : Nat) (stored out : Key) where
  entry : Reader
  final : Reader
  raw : Tree
  inputsKept : BetaReadback.Keeps entry session
  resultKept : BetaReadback.Keeps final session
  observed : checked entry final index stored out raw = true

-- The variable's stored type lives before its own binder. Reuse the same
-- lifted read both at the graph writer and at a physical inference return.
theorem lifted_binding {read : Reader} {ctx : Locals} (stack : Stack read keys ctx)
    (hit : keys[index]? = some stored) (ret : Return read index stored out) :
    ∃ (i : Fin ctx.depth) (m : Nat) (A : Tm m) (r : Ren m ctx.depth),
      i.val = index ∧ BindingSlot ctx.ctx i A r ∧ Reads read out (erase (ren r A)) := by
  obtain ⟨i,m,A,r,rfl,slot,original⟩ := selected stack hit
  have obs := ret.observed
  simp only [checked, returnedTree, Bool.and_eq_true] at obs
  have start := BetaReadback.retain ret.inputsKept (BetaReadback.follows_iff.mp obs.1)
  have finish := BetaReadback.retain ret.resultKept (BetaReadback.follows_iff.mp obs.2)
  rw [unique_read start original] at finish
  have lifted (j : Fin m) : (r j).val = shiftedIndex 0 (i.val+1) j.val := by
    simp [shiftedIndex, (binding_slot_type slot).2, Nat.add_assoc]
  rw [← erase_shift A r 0 (i.val+1) lifted] at finish
  exact ⟨i,m,A,r,rfl,slot,finish⟩

theorem variable_write {read : Reader} {v : View ids}
    {maps : Omega.DriverFlow.Application.Operands (Fin ids.length) → Fin ids.length → Prop} (live : reindex read ids = some v)
    (ds : List (DeclRow (Fin ids.length))) (hs : List (Fin ids.length)) (h k : Fin ids.length)
    (context : readBindings (v.graph ds) hs = some ctx)
    (row : read ids[h.val] = some (.variable index))
    (bound : index < hs.length)
    (position : (hs.map (fun i => ids[i.val]))[hs.length-1-index]? = some stored)
    (ret : Return read index stored ids[k.val]) :
    WriteRead (v.graph ds) maps ctx h k := by
  have hit : (hs.map (fun i => ids[i.val])).reverse[index]? = some stored := by
    rw [row_from_end (by simpa using bound)]
    simpa using position
  obtain ⟨i,m,A,r,rfl,slot,finish⟩ := lifted_binding (stored_stack live ds hs context) hit ret
  have input : Reads read ids[h.val] (erase (.var i)) := .var row
  have gr := read_exact.mp ((physical_readback live ds h (.var i)).mp input)
  cases gr with
  | var =>
    exact .leaf (.localVar i A r (by assumption) slot ((physical_readback live ds ..).mp finish))

-- The observation and stored context refer to the very key on a cache write.
-- The return theorem below selects this case by reading the original subject.
def FreshVariable {read : Reader} {ids : List Key} (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (w : Write Locals Key) (index : Nat) : Prop :=
  ∃ (hs : List (Fin ids.length)) (h k : Fin ids.length) (stored : Key),
    ids[h.val] = w.request.term ∧ ids[k.val] = w.child ∧
    readBindings (v.graph ds) hs = some w.request.context ∧
    index < hs.length ∧ (hs.map (fun i => ids[i.val]))[hs.length-1-index]? = some stored ∧ Nonempty (Return read index stored w.child)

def Fresh {read : Reader} {ids : List Key} (v : View ids) (ds : List (DeclRow (Fin ids.length))) (w : Write Locals Key) :=
  match read w.request.term with
  | some (.variable i) => FreshVariable (read:=read) v ds w i
  | _ => RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child

theorem recorded {read : Reader} {v : View ids} (live : reindex read ids = some v)
    (ds : List (DeclRow (Fin ids.length))) (w : Write Locals Key)
    (seen : RecordedRequest v ds limit scopes w.request) (input : Fresh (read:=read) v ds w) :
    RecordedRequest v ds limit scopes w.request ∧
    RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child := by
  unfold Fresh at input
  split at input
  · rename_i i subject
    obtain ⟨hs,h,k,stored,query,out,ctx,bound,position,⟨ret⟩⟩ := input
    rw [← query] at subject
    rw [← out] at ret
    exact recorded_ordinary_write live ds ⟨seen,h,k,query,out,variable_write live ds hs h k ctx subject bound position ret⟩
  · exact ⟨seen,input⟩

open Omega.DriverFlow.Compiled in
theorem cached_result {read : Reader} {v : View ids} (live : reindex read ids = some v)
    (ds : List (DeclRow (Fin ids.length))) (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read initial)
    (wanted : RecordedRequest v ds limit scopes q)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (writes : ∀ w ∈ hist, RecordedRequest v ds limit scopes w.request ∧ Fresh (read:=read) v ds w) :
    PhysicalTyping read (signature (v.graph ds)) q.context q.term k := by
  apply arena_handle_return live past wanted run
  intro w hw
  obtain ⟨seen,event⟩ := writes w hw
  exact recorded live ds w seen event

#print axioms stored_stack
#print axioms row_from_end
#print axioms variable_write
#print axioms recorded
#print axioms cached_result
end Omega.Strengthening.Runtime.VariableWrites
