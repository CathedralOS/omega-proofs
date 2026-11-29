import Init

namespace Omega.Closure

-- Roots are judgment terms. A term node leads to its subterms or its named
-- declaration. A declaration node leads to its type and optional body.
inductive Reach {V : Type} (next : V → List V) (roots : List V) : V → Prop where
  | root {v} : v ∈ roots → Reach next roots v
  | step {u v} : Reach next roots u → v ∈ next u → Reach next roots v

-- A completed worklist execution. Visiting a node schedules all its edges.
inductive Run {V : Type} (next : V → List V) : List V → List V → List V → Prop where
  | stop (seen) : Run next seen [] seen
  | skip {seen x todo out} : x ∈ seen → Run next seen todo out →
      Run next seen (x :: todo) out
  | visit {seen x todo out} : Run next (x :: seen) (next x ++ todo) out →
      Run next seen (x :: todo) out

private theorem run_covers {V : Type} [DecidableEq V] {next : V → List V} {seen todo out : List V}
    (r : Run next seen todo out) :
    (∀ x ∈ seen, x ∈ out) ∧ (∀ x ∈ todo, x ∈ out) ∧
      (∀ x ∈ out, x ∉ seen → ∀ y ∈ next x, y ∈ out) := by
  induction r with
  | stop s =>
    constructor
    · exact fun _ h => h
    constructor
    · intro _ h; cases h
    · intro _ h hn; exact False.elim (hn h)
  | skip old _ ih =>
    obtain ⟨s, t, closed⟩ := ih
    refine ⟨s, ?_, closed⟩
    intro x hx
    cases hx with
    | head => exact s _ old
    | tail _ rest => exact t x rest
  | @visit s x t out _ ih =>
    obtain ⟨s', t', closed⟩ := ih
    refine ⟨fun a ha => s' a (.tail _ ha), ?_, ?_⟩
    · intro a ha
      cases ha with
      | head => exact s' x (.head _)
      | tail _ ht => exact t' a (List.mem_append_right _ ht)
    · intro a ha notOld y hy
      by_cases eq : a = x
      · cases eq
        exact t' y (List.mem_append_left _ hy)
      · apply closed a ha _ y hy
        intro hin
        cases hin with
        | head => exact eq rfl
        | tail _ hs => exact notOld hs

private theorem split_append {V : Type} {x : V} {a b : List V}
    (h : x ∈ a ++ b) : x ∈ a ∨ x ∈ b := by
  induction a with
  | nil => exact .inr h
  | cons y ys ih =>
    cases h with
    | head => exact .inl (.head _)
    | tail _ rest =>
      cases ih rest with
      | inl left => exact .inl (.tail _ left)
      | inr right => exact .inr right

private theorem run_preserves {V : Type} {next : V → List V} {seen todo out : List V}
    (r : Run next seen todo out) (p : V → Prop) (step : ∀ x, p x → ∀ y ∈ next x, p y) :
    (∀ x ∈ seen, p x) → (∀ x ∈ todo, p x) → ∀ x ∈ out, p x := by
  induction r with
  | stop => intro hs _; exact hs
  | skip _ _ ih => intro hs ht; exact ih hs (fun x hx => ht x (.tail _ hx))
  | @visit s x t out _ ih =>
    intro hs ht
    have px := ht x (.head _)
    apply ih
    · intro a ha
      cases ha with
      | head => exact px
      | tail _ ha => exact hs a ha
    · intro a ha
      cases split_append ha with
      | inl hx => exact step x px a hx
      | inr h => exact ht a (.tail _ h)

theorem reach_iff_visited {V : Type} [DecidableEq V] {next : V → List V} {roots out : List V}
    (completed : Run next [] roots out) (x : V) : Reach next roots x ↔ x ∈ out := by
  obtain ⟨_, rootsIn, edgesIn⟩ := run_covers completed
  constructor
  · intro h
    induction h with
    | root h => exact rootsIn _ h
    | step _ edge ih => exact edgesIn _ ih (fun h => nomatch h) _ edge
  · exact run_preserves completed (Reach next roots) (fun _ h _ e => .step h e)
      (fun _ h => nomatch h) (fun _ h => .root h) x

theorem completed_authorization {V : Type} [DecidableEq V] {next : V → List V}
    {root out : List V} (r : Run next [] root out) (isGrant granted : V → Prop)
    (policy : ∀ v ∈ out, isGrant v → granted v) :
    ∀ v, Reach next root v → isGrant v → granted v := by
  intro v reached isOpaque
  exact policy v ((reach_iff_visited r v).mp reached) isOpaque

-- The unvisited list provides a termination measure, even for cyclic graphs.
def finish {n : Nat} (next : Fin n → List (Fin n)) (unseen seen todo : List (Fin n))
    (cover : ∀ v, v ∈ unseen ∨ v ∈ seen) : {out // Run next seen todo out} :=
  match todo with
  | [] => ⟨seen, .stop seen⟩
  | x :: tail =>
    if fresh : x ∈ unseen then
      let rest := finish next (unseen.erase x) (x :: seen) (next x ++ tail) (by
        intro v
        by_cases eq : v = x
        · exact Or.inr (eq ▸ .head _)
        · cases cover v with
          | inl u => exact Or.inl ((List.mem_erase_of_ne eq).mpr u)
          | inr s => exact Or.inr (.tail _ s))
      ⟨rest.val, .visit rest.property⟩
    else
      let rest := finish next unseen seen tail cover
      ⟨rest.val, .skip ((cover x).resolve_left fresh) rest.property⟩
termination_by (unseen.length, todo.length)
decreasing_by
  · apply Prod.Lex.left
    rw [List.length_erase_of_mem fresh]
    have pos := List.length_pos_of_mem fresh
    omega
  · exact Prod.Lex.right _ (by simp)

def visited {n : Nat} (next : Fin n → List (Fin n)) (roots : List (Fin n)) :=
  finish next (List.finRange n) [] roots (fun v => Or.inl (List.mem_finRange v))

def assumptions {n : Nat} (next : Fin n → List (Fin n)) (root : List (Fin n))
    (opaqueGrant : Fin n → Bool) : List (Fin n) :=
  (visited next root).val.filter opaqueGrant

theorem assumption_iff {n : Nat} (next : Fin n → List (Fin n)) (root : List (Fin n))
    (opaqueGrant : Fin n → Bool) (v : Fin n) :
    v ∈ assumptions next root opaqueGrant ↔ Reach next root v ∧ opaqueGrant v = true := by
  unfold assumptions
  rw [List.mem_filter]
  exact and_congr_left (fun _ => (reach_iff_visited (visited next root).property v).symm)

theorem authorization {n : Nat} (next : Fin n → List (Fin n)) (root : List (Fin n))
    (opaqueGrant : Fin n → Bool) (granted : Fin n → Prop)
    (permitted : ∀ v ∈ assumptions next root opaqueGrant, granted v) :
    ∀ v, Reach next root v → opaqueGrant v = true → granted v := by
  intro v reachable isGrant
  exact permitted v ((assumption_iff next root opaqueGrant v).mpr ⟨reachable, isGrant⟩)

-- The total search stops on the cycle 0 → 1 → 0, reaches 2, and leaves 3 unused.
private def cycleEdges (v : Fin 4) : List (Fin 4) :=
  if v == 0 then [1] else if v == 1 then [0, 2] else []

def cycleCheck : Bool := assumptions cycleEdges [0, 0] (fun v => v == 2 || v == 3) == [2]

#print axioms reach_iff_visited
#print axioms completed_authorization
#print axioms assumption_iff
#print axioms authorization

end Omega.Closure

-- The comparison has eight selectable roots. Declaration indexes match the
-- checked signatures in src/main.rs. Vertex 11 represents a nested Id term.
private def dependencies (useB assumeC : Bool) (v : Fin 12) : List (Fin 12) :=
  match v.val with
  | 0 => []
  | 1 | 2 => [0]
  | 3 => [0, 1]
  | 4 => [0, if useB then 2 else 3]
  | 5 => if assumeC then [0] else [0, 4]
  | 6 => [0]
  | 7 => [6, 5]
  | 8 => []
  | 9 => [0, 8]
  | 10 => [0, 8, 9]
  | _ => [0, 7, 1]

private def grantAt (assumeC : Bool) (v : Fin 12) :=
  v.val < 3 || (assumeC && v.val == 5)

def main : IO Unit := do
  unless Omega.Closure.cycleCheck do throw (IO.userError "unexpected closure of cyclic graph")
  let candidates : List (Fin 12) := [3, 4, 5, 7, 11, 8, 9, 10]
  for useB in [false, true] do
    for assumeC in [false, true] do
      for mask in List.range 256 do
        let roots := candidates.zipIdx.filterMap (fun (v, i) => if mask.testBit i then some v else none)
        let roots := roots ++ roots.take 1
        let used := Omega.Closure.assumptions (dependencies useB assumeC) roots (grantAt assumeC)
        let bits := used.foldl (fun bits v => bits ||| (1 <<< v.val)) 0
        IO.println s!"{useB} {assumeC} {mask} {bits}"
