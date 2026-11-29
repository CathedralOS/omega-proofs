import ArenaAllocationLog

namespace Omega.Strengthening.Runtime.RecursiveInference.OrdinaryAllocation
open ArenaGrants ArenaSummary ArenaAllocationLog

abbrev Origin := Key × TermRow Key

-- A literal universe has no level parameter and a monomorphic name has no
-- level arguments. The two child reads of a compound follow Rust's short circuit.
def parameter (flag : Key → Option Bool) : TermRow Key → Option Bool
  | .variable _ | .sort _ | .constant _ => some false
  | .pi l r | .lambda l r | .apply l r => do
    let first ← flag l
    if first then return true else flag r

def flagAt (log : Log) (limit n : Nat) (row : TermRow Key) :=
  parameter (fun h => ((log.atHeap limit n).required h).map fun _ => false) row

-- The caller's allocation trace gives the term constructor and the slot
-- and generation returned by the allocator. A write also records the parameter flag of that constructor.
structure State where
  arena : Snapshot
  flag : Key → Option Bool

def State.uniform (p : State) : Prop := ∀ h, p.flag h = (p.arena.required h).map (fun _ => false)

def State.empty (imported : List Origin) : State := ⟨initial (readRows imported),fun _ => none⟩

def write (p : State) (x : Origin) : Insertion := ⟨x.1,x.2,parameter p.flag x.2⟩

def advance (limit : Nat) (p : State) (x : Origin) : State :=
  let w := write p x
  let bound := CacheScope.rowBound p.arena.required limit w.row
  ⟨ArenaSummary.insert limit p.arena w,fun h =>
    if h.slot = w.key.slot then
      if h = w.key then bound.bind fun _ => w.hasLevelParams else none
    else p.flag h⟩

private theorem parameter_copy (p : State) (ok : p.uniform) (row : TermRow Key) :
    parameter p.flag row = parameter (fun h => (p.arena.required h).map fun _ => false) row :=
  congrArg (fun f => parameter f row) (funext ok)

private theorem copied_value (fn : Key → Option Nat) (row : TermRow Key) :
    (parameter (fun h => (fn h).map fun _ => false) row).map (fun _ => false) =
    parameter (fun h => (fn h).map fun _ => false) row := by
  cases row with
  | «variable» | sort | constant => rfl
  | pi a b | lambda a b | apply a b =>
    cases f : fn a <;> cases g : fn b <;> simp [parameter,f,g]

theorem advance_preserves (limit : Nat) (p : State) (x : Origin) (valid : p.uniform) :
    (advance limit p x).uniform := by
  intro h
  cases x with
  | mk k r =>
    by_cases eq : h.slot = k.slot
    · by_cases same : h = k
      · subst h
        have hcomp := copied_value p.arena.required r
        have copy := parameter_copy p valid r
        cases b : CacheScope.rowBound p.arena.required limit r <;>
          cases f : parameter p.flag r <;> simp [Snapshot.required] at b
        all_goals
          simp [← copy,f] at hcomp
          simp [advance,write,ArenaSummary.insert,Snapshot.required,ScopeHistory.required,b,f,guard] <;> try congr 1
      · simp [advance,write,ArenaSummary.insert,Snapshot.required,ScopeHistory.required,eq,same]
    · simpa [advance,write,ArenaSummary.insert,Snapshot.required,ScopeHistory.required,eq] using valid h

def plan (limit : Nat) (p : State) : List Origin → List Insertion
  | [] => []
  | x::xs => write p x :: plan limit (advance limit p x) xs

def build (imported rows : List Origin) (limit : Nat) : Log :=
  ⟨imported,plan limit (State.empty imported) rows⟩

private theorem prefix_flag (limit : Nat) (p : State) (rank : Nat) (xs : List Origin)
    (same : p.uniform) (found : (plan limit p xs)[rank]? = some w) :
    let p' := ((plan limit p xs).take rank).foldl (ArenaSummary.insert limit) p.arena
    parameter (fun h => (p'.required h).map fun _ => false) w.row = w.hasLevelParams := by
  induction xs generalizing p rank with
  | nil => cases found
  | cons x tail ih =>
    cases rank with
    | zero =>
      change some (write p x) = some w at found
      cases found
      exact (parameter_copy p same x.2).symm
    | succ n =>
      exact ih (advance limit p x) n (advance_preserves limit p x same) found

theorem flags_exact (imported rows : List Origin) (limit : Nat)
    (i : Fin (build imported rows limit).writes.length) :
    let log := build imported rows limit
    flagAt log limit i.val log.writes[i].row = log.writes[i].hasLevelParams := by
  exact prefix_flag limit (State.empty imported) i.val rows (fun _ => by
    simp [State.empty,ArenaSummary.initial,Snapshot.required,ScopeHistory.required]) (List.getElem?_eq_getElem i.isLt)

private theorem plan_keys (limit : Nat) (p : State) (rows : List Origin) :
    (plan limit p rows).map (fun w => (w.key,w.row)) = rows := by
  induction rows generalizing p with
  | nil => rfl
  | cons x tail ih => exact congrArg (List.cons x) (ih (advance limit p x))

theorem origins (imported rows : List Origin) (limit : Nat) :
    (build imported rows limit).writes.map (fun w => (w.key,w.row)) = rows :=
  plan_keys limit _ rows

-- A receipt's input rows and returned handles are sufficient to reconstruct
-- the parameter flags at every insertion.
def exactCalls (p : Snapshot) (limit : Nat) : List Insertion → Prop
  | [] => True
  | w::rest =>
    w.hasLevelParams = parameter (fun h => (p.required h).map fun _ => false) w.row ∧
    exactCalls (ArenaSummary.insert limit p w) limit rest

private theorem copy_iff (limit : Nat) (p : State) (start : p.uniform) (writes : List Insertion) :
    plan limit p (writes.map (fun w => (w.key,w.row))) = writes ↔ exactCalls p.arena limit writes := by
  induction writes generalizing p with
  | nil => simp [plan,exactCalls]
  | cons w rest ih =>
    constructor
    · intro found
      obtain ⟨same,ls⟩ := List.cons.inj (show write p (w.key,w.row) ::
          plan limit (advance limit p (w.key,w.row)) (rest.map (fun s => (s.key,s.row))) =
          w :: rest from found)
      have held := (ih (advance limit p (w.key,w.row)) (advance_preserves limit p _ start)).mp ls
      exact ⟨(congrArg Insertion.hasLevelParams same).symm.trans (parameter_copy p start _),
        by change exactCalls (ArenaSummary.insert limit _ (write p _)) _ _ at held; rwa [same] at held⟩
    · rintro ⟨member,tail⟩
      have same : write p (w.key,w.row) = w := by
        cases w
        exact congrArg _ ((parameter_copy p start _).trans member.symm)
      change write p _ :: plan limit (advance limit p _) _ = w :: rest
      rw [List.cons.injEq]
      refine ⟨same,(ih _ (advance_preserves limit p _ start)).mpr ?_⟩
      change exactCalls (ArenaSummary.insert limit p.arena (write p _)) limit rest
      rwa [same]

theorem rebuild_iff (log : Log) (limit : Nat) :
    build log.imported (log.writes.map (fun w => (w.key,w.row))) limit = log ↔
    exactCalls (initial (readRows log.imported)) limit log.writes := by
  cases log with
  | mk imported writes =>
    have pair := copy_iff limit (State.empty imported) (by
      intro h; simp [State.empty,ArenaSummary.initial,Snapshot.required,ScopeHistory.required]) writes
    exact ⟨fun h => pair.mp (congrArg (fun l => l.writes) h),
      fun h => congrArg (Log.mk imported) (pair.mpr h)⟩

#print axioms rebuild_iff
#print axioms advance_preserves
#print axioms flags_exact
#print axioms origins
end Omega.Strengthening.Runtime.RecursiveInference.OrdinaryAllocation
