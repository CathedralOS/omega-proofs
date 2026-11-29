import CompiledHandles
import DecodedCache

namespace Omega.Strengthening.CacheScope.Session
open ArenaGrants StoredGraph Omega.DriverFlow.Handles
open Omega.DriverFlow.Compiled (program)

structure Locals where
  depth : Nat
  ctx : Ctx depth

-- An open request can use the original scope identifier zero. Its recorded
-- binder sequence determines reuse. Closed requests use the graph summary.
def Seen (g : Graph) (limit : Nat) (scopes : Nat → Option Locals)
    (q : Request Locals (Fin g.size)) : Prop :=
  q.closed = (q.closed && (graphBound g limit q.term == some 0)) ∧
  (q.closed = false → scopes q.localScope = some q.context)

theorem closed_flag_of_exact {flag summary : Bool} (eq : flag = summary) :
    flag = (flag && summary) := by cases flag <;> simp_all

theorem seen_of_exact (flag : q.closed = (graphBound g limit q.term == some 0))
    (localKey : q.closed = false → scopes q.localScope = some q.context) :
    Seen g limit scopes q := ⟨closed_flag_of_exact flag,localKey⟩

def TypedHandles (g : Graph) (s : Sig) (locals : Locals) (term result : Fin g.size) : Prop :=
  ∃ t T, readTerm g g.size locals.depth term = some t ∧
    readTerm g g.size locals.depth result = some T ∧ Synth s locals.ctx t T

def later (e : Extends g g') (q : Request Locals (Fin g.size)) : Request Locals (Fin g'.size) :=
  ⟨q.context,q.term.castLE e.size,q.closed,q.localScope⟩

-- A run may observe its request before inference allocates its result. Both
-- pieces of evidence survive in the graph containing all rows of the session.
theorem seen_after (e : Extends g g') (seen : Seen g limit scopes q) :
    Seen g' limit scopes (later e q) := by
  exact ⟨seen.1.trans (congrArg (fun b => q.closed && (b == some 0)) (retained_bound e limit q.term).symm),seen.2⟩

theorem typed_after (e : Extends g g') (typed : TypedHandles g s locals h k) :
    TypedHandles g' s locals (h.castLE e.size) (k.castLE e.size) := by
  obtain ⟨t,T,it,ik,d⟩ := typed
  exact ⟨t,T,read_after e _ it,read_after e _ ik,d⟩

theorem same_key (g : Graph) (s : Sig) (limit : Nat) (scopes : Nat → Option Locals) :
    Transports (Seen g limit scopes) (TypedHandles g s) := by
  intro q dest k seen target key known
  have subject : q.term = dest.term := congrArg Prod.snd key
  by_cases closed : graphBound g limit q.term = some 0
  · obtain ⟨_,_,input,output,der⟩ := known
    obtain ⟨t,T,_,_,_,ih,ik,judgment⟩ := decoded_cache_reuse
      g q.term k q.context.ctx dest.context.ctx closed input output der
    exact ⟨_,_,subject ▸ ih,ik,judgment⟩
  · have destOpen : graphBound g limit dest.term ≠ some 0 := subject ▸ closed
    have flag : q.closed = false := by simpa [closed] using seen.1
    have other : dest.closed = false := by simpa [destOpen] using target.1
    have eq := congrArg Prod.fst key
    simp [Request.key,flag,other] at eq
    have src := seen.2 flag
    rw [eq, target.2 other] at src
    exact Option.some.inj src ▸ subject ▸ known

-- One physical cache can serve all the requests that build up a certificate
-- context. A fresh write supplies a judgment at the writer's actual context.
def Writes (g : Graph) (s : Sig) (limit : Nat) (scopes : Nat → Option Locals)
    (hist : List (Write Locals (Fin g.size))) : Prop :=
  ∀ w ∈ hist, Seen g limit scopes w.request ∧ TypedHandles g s w.request.context w.request.term w.child

inductive History (g : Graph) (s : Sig) (limit : Nat) (scopes : Nat → Option Locals) :
    Table (Fin g.size) → Prop where
  | empty : History g s limit scopes (fun _ => none)
  | run : History g s limit scopes src.table → Run Compiled.operands program src dst hist →
      Writes g s limit scopes hist → History g s limit scopes dst.table

theorem every_entry (past : History g s limit scopes table) (wanted : Seen g limit scopes q)
    (found : table q.key = some k) : TypedHandles g s q.context q.term k := by
  induction past generalizing k with
  | empty => contradiction
  | run _ run writes ih =>
    exact replay_valid (same_key g s limit scopes) wanted (fun h => ih (k := h)) writes
      ((Compiled.all_entries run q.key).symm.trans found)

theorem inferred_result (past : History g s limit scopes initial) (wanted : Seen g limit scopes q)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (writes : Writes g s limit scopes hist) : TypedHandles g s q.context q.term k :=
  Compiled.decoded_reuse (same_key g s limit scopes) wanted run (fun _ => every_entry past wanted) writes

-- The declaration was stored before this binder and its newer siblings.
-- Extending the scope once lifts all its free variables by one.
inductive BindingSlot : {n m : Nat} → Ctx n → Fin n → Tm m → Ren m n → Prop where
  | here (Γ : Ctx m) (A : Tm m) : BindingSlot (.ext Γ A) 0 A Fin.succ
  | older {Γ : Ctx n} (B : Tm n) : BindingSlot Γ i A r →
      BindingSlot (.ext Γ B) i.succ A (Fin.succ ∘ r)

theorem binding_slot_type {Γ : Ctx n} (slot : BindingSlot Γ i A r) :
    Γ.get i = ren r A ∧ ∀ j, (r j).val = j.val + i.val + 1 := by
  induction slot with
  | here => exact ⟨rfl,fun j => by simp⟩
  | older _ _ ih =>
    constructor
    · simp [Ctx.get, ih.1, ren_ren]
    · intro j
      simp only [Function.comp_apply, Fin.val_succ]
      have := ih.2 j
      omega

-- Data read at a leaf writer: a physical variable's lifted type, the emitted
-- successor sort, or the very type handle of the selected declaration.
inductive LeafRead (g : Graph) (locals : Locals) (h k : Fin g.size) : Prop where
  | localVar (i : Fin locals.depth) (A : Tm m) (r : Ren m locals.depth) :
      get g h = .variable i.val → BindingSlot locals.ctx i A r →
      readTerm g g.size locals.depth k = some (ren r A) → LeafRead g locals h k
  | sortType (level : Nat) : get g h = .sort level → get g k = .sort (level + 1) → LeafRead g locals h k
  | constant (i : Nat) (row : DeclRow (Fin g.size)) (d : Decl) :
      get g h = .constant i → rows g i = some row → readDecl g row = some d →
      k = row.type → LeafRead g locals h k

theorem leaf_writer (read : LeafRead g locals h k) : TypedHandles g (signature g) locals h k := by
  cases read with
  | localVar i A r subject slot result =>
    refine ⟨.var i, ren r A, read_exact.mpr (.var i subject), result, ?_⟩
    rw [← (binding_slot_type slot).1]
    exact .var i
  | sortType l subject result =>
    exact ⟨.univ l, .univ (l+1), read_exact.mpr (.sort subject), read_exact.mpr (.sort result), .sort⟩
  | constant i row d subject found decoded result =>
    subst k
    have ty := (decl_exact.mp decoded).1
    exact ⟨.const i, weaken d.ty, read_exact.mpr (.const subject), read_exact.mpr (stored_closed_weaken ty),
      .const (by simp [signature,found,decoded])⟩

theorem inferred_from_leaf_writes (past : History g (signature g) limit scopes initial) (wanted : Seen g limit scopes q)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (writes : ∀ w ∈ hist, Seen g limit scopes w.request ∧ LeafRead g w.request.context w.request.term w.child) :
    TypedHandles g (signature g) q.context q.term k :=
  inferred_result past wanted run fun w hw => ⟨(writes w hw).1, leaf_writer (writes w hw).2⟩

#print axioms binding_slot_type
#print axioms leaf_writer
#print axioms inferred_from_leaf_writes

-- Two calls through the actual compiled miss and hit rules. Only the first
-- caller supplies a synthesis judgment. The second caller may have other binders.
theorem miss_then_hit (a b : Request Locals (Fin g.size)) (k : Fin g.size)
    (src : Seen g limit scopes a) (dst : Seen g limit scopes b) (key : a.key = b.key)
    (typed : TypedHandles g s a.context a.term k) :
    ∃ table, Run Compiled.operands program ⟨.infer a,[],fun _ => none⟩
        ⟨.inferred k,[],table⟩ [⟨a,k⟩] ∧
      Run Compiled.operands program ⟨.infer b,[],table⟩ ⟨.inferred k,[],table⟩ [] ∧
      TypedHandles g s b.context b.term k := by
  have miss := Compiled.miss_path (tail := []) (q := a) (initial := fun _ => none) rfl k
  have found : put (fun _ => none) a.key k b.key = some k := by simp [put,key]
  have hit := Compiled.hit_path (tail := []) (q := b) found
  have writes : Writes g s limit scopes [⟨a,k⟩] := by
    intro w mem; simp only [List.mem_singleton] at mem; subst w; exact ⟨src,typed⟩
  have past := History.run History.empty miss writes
  exact ⟨_,miss,hit,inferred_result past dst hit (by intro w hw; contradiction)⟩

private abbrev exampleGraph : Graph :=
  ⟨3, fun h => if h.val = 0 then .variable 0 else .sort (h.val-1), []⟩
private abbrev oneBinder (l : Nat) : Locals := ⟨1,.ext .empty (.univ l)⟩
private def exampleScopes : Nat → Option Locals
  | 0 => some (oneBinder 0)
  | 1 => some (oneBinder 1)
  | _ => none

-- Both visits to the closed universe use key zero even though the later
-- context has a different binder. The miss supplies the other universe row.
example (s : Sig) :
    let a : Request Locals (Fin exampleGraph.size) := ⟨oneBinder 0,1,true,0⟩
    let b : Request Locals (Fin exampleGraph.size) := ⟨oneBinder 1,1,true,1⟩
    ∃ table, Run Compiled.operands program ⟨.infer a,[],fun _ => none⟩ ⟨.inferred 2,[],table⟩ [⟨a,2⟩] ∧
      Run Compiled.operands program ⟨.infer b,[],table⟩ ⟨.inferred 2,[],table⟩ [] ∧
      TypedHandles exampleGraph s b.context b.term 2 := by
  intro a b
  have typed : TypedHandles exampleGraph s a.context a.term 2 := ⟨.univ 0,.univ 1,rfl,rfl,.sort⟩
  obtain ⟨table,miss,hit,valid⟩ := miss_then_hit (g := exampleGraph) (s := s)
    (limit := 4294967295) (scopes := exampleScopes) a b 2
    ⟨by rw [graphBound]; rfl,by simp [a]⟩ ⟨by rw [graphBound]; rfl,by simp [b]⟩ rfl typed
  exact ⟨table,miss,hit,valid⟩

-- A restored universe can first be cached under the original scope zero.
-- A subsequent closed lookup can safely reuse it under a different binder.
example (s : Sig) :
    let a : Request Locals (Fin exampleGraph.size) := ⟨oneBinder 0,1,false,0⟩
    let b : Request Locals (Fin exampleGraph.size) := ⟨oneBinder 1,1,true,1⟩
    ∃ table, Run Compiled.operands program ⟨.infer a,[],fun _ => none⟩ ⟨.inferred 2,[],table⟩ [⟨a,2⟩] ∧
      Run Compiled.operands program ⟨.infer b,[],table⟩ ⟨.inferred 2,[],table⟩ [] ∧
      TypedHandles exampleGraph s b.context b.term 2 := by
  intro a b
  apply miss_then_hit (limit:=4294967295) (scopes:=exampleScopes) a b 2
  · exact ⟨rfl,fun _ => rfl⟩
  · exact ⟨by rw [graphBound]; rfl,by simp [b]⟩
  · rfl
  · exact ⟨.univ 0,.univ 1,rfl,rfl,.sort⟩

-- For the open variable the initial binder sequence also has identifier zero.
-- Reusing its result at the sibling would assign the wrong universe to it.
theorem wrong_open_result (s : Sig) :
    TypedHandles exampleGraph s (oneBinder 0) 0 1 ∧ ¬ TypedHandles exampleGraph s (oneBinder 1) 0 1 := by
  constructor
  · exact ⟨.var 0,.univ 0,rfl,rfl,.var 0⟩
  · rintro ⟨t,T,it,ik,d⟩
    change some (.var 0 : Tm 1) = some t at it
    change some (.univ 0 : Tm 1) = some T at ik
    cases it; cases ik; cases d

#print axioms wrong_open_result
#print axioms miss_then_hit
#print axioms same_key
#print axioms every_entry
#print axioms inferred_result
end Omega.Strengthening.CacheScope.Session
