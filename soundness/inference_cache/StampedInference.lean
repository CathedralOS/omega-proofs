import CallAlignment

namespace Omega.Strengthening.Runtime.StampedInference
open ArenaGrants StoredGraph CacheScope.Session RecursiveInference.InferenceCallTree
open Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck.CallTrace Omega.DriverFlow.RootCheck.CallNesting

-- The two stamps around a memo write share a budget and a physical heap.
-- Their cache tables differ by precisely the insertion recorded by the forest.
inductive Mark
  | miss (q : Nat × Key)
  | hit (q : Nat × Key) (value : Key)
  | beforeStore (q : Nat × Key) (value : Key)
  | afterStore (q : Nat × Key) (value : Key)
  deriving DecidableEq

structure Stamp (σ : Type) where
  mark : Mark
  position : Nat × σ

private def receipt (o : Opening Key Locals Key) (hs : List (Fin n)) (k : Key)
    (first last : Nat × σ) (final : Table Key) : Receipt n σ :=
  ⟨hs,o.request.term,(first.1,first.2,o.initial),k,last.1,last.2,final⟩

private def node (r : Receipt n σ) (children : List (RecursiveInference.InferenceCallTree.Tree n σ)) :=
  match children with
  | [] => RecursiveInference.InferenceCallTree.Tree.node r 0 Fin.elim0
  | t :: ts => RecursiveInference.InferenceCallTree.Tree.node r (t :: ts).length (t :: ts).get

-- The remaining stamps belong to later siblings or to the caller's store.
-- Recording those boundaries rules out matching the right handles at the wrong depth.
inductive Reads {σ : Type} (ids : List Key) : CallAlignment.Calls → List (Stamp σ) →
    List (RecursiveInference.InferenceCallTree.Tree ids.length σ) → List (Stamp σ) → Prop where
  | nil : Reads ids .nil xs [] xs
  | hit : CheckSessionInference.ranks ids o.bindings = some hs →
      Reads ids tail rest siblings extra →
      Reads ids (.hit o k tail) (⟨.hit o.request.key k,p⟩ :: rest)
        (node (receipt o hs k p p o.initial) [] :: siblings) extra
  | miss : CheckSessionInference.ranks ids r.bindings = some hs →
      Reads ids inside rest below
        (⟨.beforeStore r.request.key r.child,last⟩ :: ⟨.afterStore r.request.key r.child,last⟩ :: tailStamps) →
      Reads ids tail tailStamps siblings extra →
      Reads ids (.miss r inside tail) (⟨.miss r.request.key,first⟩ :: rest)
        (node (receipt r.toOpening hs r.child first last (put r.beforeStore r.request.key r.child)) below :: siblings) extra

private def takeMark (m : Mark) (xs : List (Stamp σ)) :
    Option {p : (Nat × σ) × List (Stamp σ) // xs = ⟨m,p.1⟩ :: p.2} :=
  match xs with
  | [] => none
  | ⟨op,pos⟩::rest =>
    if eq : op = m then some ⟨(pos,rest),by cases eq; rfl⟩ else none

private def parse [DecidableEq σ] (ids : List Key) (f : CallAlignment.Calls) (xs : List (Stamp σ)) :
    Option {p : List (RecursiveInference.InferenceCallTree.Tree ids.length σ) × List (Stamp σ) // Reads ids f xs p.1 p.2} :=
  match f with
  | .nil => some ⟨([],xs),.nil⟩
  | .hit o k tail => do
    let ⟨(pos,rest),start⟩ ← takeMark (.hit o.request.key k) xs
    match ranked : CheckSessionInference.ranks ids o.bindings with
    | none => none
    | some hs =>
      let ⟨(siblings,extra),others⟩ ← parse ids tail rest
      return ⟨(node (receipt o hs k pos pos o.initial) [] :: siblings,extra),start ▸ Reads.hit ranked others⟩
  | .miss r inside tail => do
    let ⟨(first,rest),start⟩ ← takeMark (.miss r.request.key) xs
    match ranked : CheckSessionInference.ranks ids r.bindings with
    | none => none
    | some hs =>
      let ⟨(below,closing),nested⟩ ← parse ids inside rest
      let ⟨(before,after),saved⟩ ← takeMark (.beforeStore r.request.key r.child) closing
      let ⟨(last,tailStamps),stored⟩ ← takeMark (.afterStore r.request.key r.child) after
      if eq : before = last then
        let ⟨(siblings,extra),others⟩ ← parse ids tail tailStamps
        let rcp := receipt r.toOpening hs r.child first last (put r.beforeStore r.request.key r.child)
        return ⟨(node rcp below :: siblings,extra),by
          rw [start]
          apply Reads.miss ranked _ others
          rwa [saved,stored,eq] at nested⟩
      else none

def read [DecidableEq σ] (ids : List Key) (f : CallAlignment.Calls) (xs : List (Stamp σ)) :
    Option (List (RecursiveInference.InferenceCallTree.Tree ids.length σ)) := do
  let ⟨(trees,[]),_⟩ ← parse ids f xs | none
  return trees

theorem read_sound [DecidableEq σ] {ids : List Key} {xs : List (Stamp σ)}
    {f : CallAlignment.Calls} {ts : List (RecursiveInference.InferenceCallTree.Tree ids.length σ)}
    (ok : StampedInference.read ids f xs = some ts) : Reads ids f xs ts [] := by
  obtain ⟨⟨⟨trees,extra⟩,record⟩,_,done⟩ := Option.bind_eq_some_iff.mp ok
  cases extra <;> cases done
  exact record

private theorem parse_complete [DecidableEq σ] {ids : List Key} {xs endStamps : List (Stamp σ)}
    {f : CallAlignment.Calls} {ts : List (RecursiveInference.InferenceCallTree.Tree ids.length σ)}
    (matched : Reads ids f xs ts endStamps) :
    parse ids f xs = some ⟨(ts,endStamps),matched⟩ := by
  induction matched with
  | nil => rfl
  | hit ranked _ children =>
    simp [parse,takeMark,children]
    split <;> simp_all <;> grind
  | miss ranked _ _ inner tail =>
    simp [parse,takeMark,inner,tail]
    split <;> simp_all <;> grind

theorem read_iff [DecidableEq σ] {ids : List Key} {xs : List (Stamp σ)}
    {f : CallAlignment.Calls} {ts : List (RecursiveInference.InferenceCallTree.Tree ids.length σ)} :
    StampedInference.read ids f xs = some ts ↔ Reads ids f xs ts [] := by
  refine ⟨read_sound, fun h => ?_⟩
  simp [read,parse_complete h]

#print axioms read_iff
#print axioms read_sound
end Omega.Strengthening.Runtime.StampedInference
