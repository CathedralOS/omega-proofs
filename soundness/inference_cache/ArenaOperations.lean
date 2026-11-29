import CachePrimitives

namespace Omega.Strengthening.Runtime.RecursiveInference
open ArenaGrants Omega.DriverFlow.Handles

-- Comparison can recursively request inference. The other operations borrow
-- the arena, so their signatures omit the inference table.
structure ArenaOperations (σ : Type) where
  required : Key → σ → Option Nat
  scope : List Key → σ → Nat × σ
  read : Key → σ → Option (TermRow Key)
  shift : Key → Nat → σ → Option (Key × σ)
  instantiate : Key → σ → Except Nat Key × σ
  insert : TermRow Key → σ → Option (Key × σ)
  replace : Key → Key → σ → Option (Key × σ)
  compare : List Key → (Nat × σ × Table Key) → Key → Key → Key → Option (Bool × (Nat × σ × Table Key))

namespace ArenaOperations

-- Rust passes the constructed row to TermArena::insert at all three sites.
def leaves (a : ArenaOperations σ) : LeafCache.Primitives σ where
  required := a.required
  scope := a.scope
  read := a.read
  shift := a.shift
  instantiate := a.instantiate
  insertSort l := a.insert (.sort l)

abbrev insertPi (a : ArenaOperations σ) (d b : Key) := a.insert (.pi d b)
abbrev insertApply (a : ArenaOperations σ) (f x : Key) := a.insert (.apply f x)

-- Head reduction and application inference invoke the same substitution
-- routine. Unfolding a monomorphic name uses the same empty level arguments
-- as leaf inference and keeps the arena returned on either result.
def heads (a : ArenaOperations σ) : HeadMachine.Operations σ where
  instantiateEmpty b s := let (answer,next) := a.leaves.instantiate b s; (answer.toOption,next)
  substitute := a.replace
  insertApply := a.insertApply

theorem empty_result (a : ArenaOperations σ) {s next : σ} (ok : a.heads.instantiateEmpty b s = (some k,next)) :
    a.leaves.instantiate b s = (Except.ok k,next) := by
  cases run : a.leaves.instantiate b s with
  | mk result heap =>
    cases result <;> simp_all [heads,Except.toOption]

private def retain (table : Table Key) (result : α × σ) : α × σ × Table Key :=
  (result.1,result.2,table)

private def call (act : σ → Option (α × σ)) (s : σ × Table Key) : Option (α × σ × Table Key) :=
  (act s.1).map (retain s.2)

private theorem call_ok {act : σ → Option (α × σ)} {s next : σ × Table Key}
    (ok : call act s = some (v,next)) : act s.1 = some (v,next.1) ∧ next.2 = s.2 := by
  change (act s.1).map (retain s.2) = some (v,next) at ok
  cases ran : act s.1 with
  | none => rw [ran] at ok; contradiction
  | some pair =>
    obtain ⟨value,heap⟩ := pair
    rw [ran] at ok
    cases ok
    exact ⟨rfl,rfl⟩

private theorem retain_ok {v : α} {table : Table Key} {answer : α × σ} {next : σ × Table Key}
    (ok : retain table answer = (v,next)) : answer = (v,next.1) ∧ next.2 = table := by
  cases answer
  cases ok
  exact ⟨rfl,rfl⟩

def core (a : ArenaOperations σ) : Operations (σ × Table Key) where
  leaves := {
    required := fun h s => a.leaves.required h s.1
    scope := fun hs s => retain s.2 (a.leaves.scope hs s.1)
    read := fun h s => a.leaves.read h s.1
    shift := fun h d => call (a.leaves.shift h d)
    insertSort := fun l => call (a.leaves.insertSort l)
    instantiate := fun h s => retain s.2 (a.leaves.instantiate h s.1) }
  heads := {
    instantiateEmpty := fun b s => retain s.2 (a.heads.instantiateEmpty b s.1)
    substitute := fun b x => call (a.heads.substitute b x)
    insertApply := fun f x => call (a.heads.insertApply f x) }
  insertPi := fun d b => call (a.insertPi d b)
  compare := a.compare
  replace := fun b x => call (a.replace b x)

-- The inference scheduler carries a reduction budget beside the heap. Its
-- cache wrapper reads the same arena leaves as fresh inference does.
private def keepBudget (budget : Nat) (result : α × σ) : α × Nat × σ :=
  (result.1,budget,result.2)

def cache (a : ArenaOperations σ) : LeafCache.Primitives (Nat × σ) where
  required h s := a.leaves.required h s.2
  scope hs s := keepBudget s.1 (a.leaves.scope hs s.2)
  read h s := a.leaves.read h s.2
  shift h d s := (a.leaves.shift h d s.2).map (keepBudget s.1)
  insertSort l s := (a.leaves.insertSort l s.2).map (keepBudget s.1)
  instantiate h s := keepBudget s.1 (a.leaves.instantiate h s.2)

variable (a : ArenaOperations σ) {read : Reader} {s next : σ × Table Key}

theorem leaf_reads (raw : LeafCache.PrimitiveReads read ids a.leaves) :
    LeafCache.PrimitiveReads read ids a.core.leaves where
  row ok := raw.row ok
  inserted ok := raw.inserted (call_ok ok).1
  shifted ok := raw.shifted (call_ok ok).1
  emptyLevels ok := raw.emptyLevels (retain_ok ok).1

theorem head_reads (raw : HeadMachine.PrimitiveReads read a.heads) :
    HeadMachine.PrimitiveReads read a.core.heads where
  emptyLevels ok := raw.emptyLevels (retain_ok ok).1
  substitute ok := raw.substitute (call_ok ok).1
  insert ok := raw.insert (call_ok ok).1

theorem insertPi_call (ok : a.core.insertPi d b s = some (k,next)) :
    a.insertPi d b s.1 = some (k,next.1) := (call_ok ok).1

theorem replace_call (ok : a.core.replace b x s = some (k,next)) :
    a.replace b x s.1 = some (k,next.1) := (call_ok ok).1

-- A failed level instantiation can still return an updated arena. Both
-- success and failure preserve the budget and retain that returned arena.
theorem cache_instantiate (raw : a.leaves.instantiate h heap = (answer,after)) :
    a.cache.instantiate h (budget,heap) = (answer,budget,after) := by
  change keepBudget budget (a.leaves.instantiate h heap) = _
  rw [raw]
  rfl

theorem heads_table (table : Table Key) : HeadMachine.History (fun s => s.2 = table) a.core.heads where
  instantiateEmpty keeps ok := (retain_ok ok).2.trans keeps
  substitute keeps ok := (call_ok ok).2.trans keeps
  insertApply keeps ok := (call_ok ok).2.trans keeps

theorem allocation_table (ok : allocate a.core row s = some (k,next)) : next.2 = s.2 := by
  cases row
  all_goals first | exact (call_ok ok).2 | contradiction

theorem shift_table (ok : a.core.leaves.shift h d s = some (k,next)) : next.2 = s.2 :=
  (call_ok ok).2

theorem instantiate_table (ok : a.core.leaves.instantiate h s = (.ok k,next)) : next.2 = s.2 :=
  (retain_ok ok).2

theorem substitute_table (ok : a.core.replace b x s = some (k,next)) : next.2 = s.2 :=
  (call_ok ok).2

#print axioms leaf_reads
#print axioms head_reads
#print axioms insertPi_call
#print axioms replace_call
#print axioms cache_instantiate
#print axioms heads_table
#print axioms allocation_table
#print axioms shift_table
#print axioms instantiate_table
#print axioms substitute_table
end ArenaOperations
end Omega.Strengthening.Runtime.RecursiveInference
