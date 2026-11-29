import Family
import Closure

namespace Omega.FamilyType.Grants
open Omega.Closure

-- A domain can hold arbitrary source syntax. Each leaf supplies the global
-- references in that syntax. Moving it under binders changes only variables.
def mentions (leaf : Nat → Nat → Bool) (q : Nat) : E → Bool
  | .domain i => leaf i q
  | .const k _ => k == q
  | .var _ | .sortParam _ => false
  | .app a b | .pi a b => mentions leaf q a || mentions leaf q b
  | .shift _ _ t => mentions leaf q t

private theorem in_apps (f : E) (xs : List E) :
    mentions leaf q (apps f xs) = (mentions leaf q f || xs.any (mentions leaf q)) := by
  induction xs generalizing f with
  | nil => simp [apps]
  | cons x xs ih =>
    change mentions leaf q (apps (.app f x) xs) = _
    simp [ih, mentions, Bool.or_assoc]

private theorem in_bind (xs : List E) (t : E) :
    mentions leaf q (bind xs t) = (xs.any (mentions leaf q) || mentions leaf q t) := by
  induction xs with
  | nil => simp [bind]
  | cons x xs ih =>
    change (mentions leaf q x || mentions leaf q (bind xs t)) = _
    simp [ih, Bool.or_assoc]

private theorem in_shifted (xs : List E) (c a : Nat) :
    (shifted xs c a).any (mentions leaf q) = xs.any (mentions leaf q) := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [shifted, mentions, ih]

private theorem in_names (skip n : Nat) : (names skip n).any (mentions leaf q) = false := by
  simp [names, List.any_map, Function.comp_def, mentions]

private theorem in_family (base m lvl np ni gap : Nat) :
    mentions leaf q (familyUse base m lvl np ni gap) = (base+m == q) := by
  simp [familyUse, in_apps, mentions, in_names]

-- The target-specific result mentions exactly the globals already present
-- in this family's motive, including references inside its index types.
theorem tail_mentions (base m lvl np nm nc : Nat) (idx : List E) :
    mentions leaf q (builtTail base m lvl np nm nc idx) =
    mentions leaf q (builtMotive base m lvl np idx) := by
  simp [result_syntax, motive_syntax, tail, motive, in_bind, in_shifted,
    mentions, in_family, resultUse, in_apps, in_names]

def recursorType (base lvl : Nat) (params minors : List E) (indices : List (List E))
    (m : Fin indices.length) : E :=
  builtOuter params (rows base lvl params.length 0 indices) minors
    (builtTail base m.val lvl params.length indices.length minors.length indices[m])

private theorem target_in_roster (base lvl np : Nat) (indices : List (List E))
    (m : Fin indices.length) :
    builtMotive base m.val lvl np indices[m] ∈ rows base lvl np 0 indices := by
  apply List.mem_iff_getElem.mpr
  refine ⟨m.val, by simp [rows], ?_⟩
  simp [rows]

theorem shared_mentions (base lvl : Nat) (params minors : List E) (indices : List (List E))
    (m : Fin indices.length) :
    mentions leaf q (recursorType base lvl params minors indices m) =
      (params.any (mentions leaf q) || (rows base lvl params.length 0 indices).any (mentions leaf q)
       || minors.any (mentions leaf q)) := by
  have cover := target_in_roster base lvl params.length indices m
  simp only [recursorType, outer_syntax, outer, in_bind, tail_mentions]
  cases hm : mentions leaf q (builtMotive base m.val lvl params.length indices[m]) with
  | false => simp [Bool.or_assoc]
  | true =>
    have has : (rows base lvl params.length 0 indices).any (mentions leaf q) = true :=
      List.any_eq_true.mpr ⟨_, cover, hm⟩
    simp [has]

-- An execution can enter another recursor of the same mutual block.
-- Long reduction sequences may take this step more than once.
inductive WithSiblings {n : Nat} (next : Fin n → List (Fin n)) (roots : List (Fin n))
    (sibling : Fin n → Fin n → Prop) : Fin n → Prop where
  | root : i ∈ roots → WithSiblings next roots sibling i
  | step : WithSiblings next roots sibling i → j ∈ next i → WithSiblings next roots sibling j
  | siblingCall : WithSiblings next roots sibling i → sibling i j → WithSiblings next roots sibling j

structure Block (n : Nat) where
  base : Nat
  level : Nat
  params : List E
  minors : List E
  indices : List (List E)
  fits : base + indices.length + minors.length + indices.length ≤ n

def ordinal (b : Block n) (m : Fin b.indices.length) : Fin n :=
  ⟨b.base + b.indices.length + b.minors.length + m.val, by have := b.fits; have := m.isLt; omega⟩

def siblings (blocks : List (Block n)) (i j : Fin n) : Prop :=
  ∃ b ∈ blocks, (∃ m, i = ordinal b m) ∧ (∃ m, j = ordinal b m)

structure Decl where
  ty : E
  body : Option E
  ordinary : Bool

def edges (leaf : Nat → Nat → Bool) (sig : Fin n → Decl) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun j =>
    mentions leaf j.val (sig i).ty || (sig i).body.any (mentions leaf j.val)

def isAssumption (sig : Fin n → Decl) (i : Fin n) : Bool :=
  (sig i).ordinary && (sig i).body.isNone

-- Block admission checks each recursor's kind, absence of a body and
-- structural equality with the type constructed for its own family.
def checked (sig : Fin n → Decl) (b : Block n) : Prop :=
  ∀ m, sig (ordinal b m) = ⟨recursorType b.base b.level b.params b.minors b.indices m, none, false⟩

private theorem same_edges {n : Nat} {b : Block n} {sig : Fin n → Decl} {leaf : Nat → Nat → Bool}
    (form : checked sig b) (m t : Fin b.indices.length) (k : Fin n) :
    k ∈ edges leaf sig (ordinal b m) ↔ k ∈ edges leaf sig (ordinal b t) := by
  simp [edges,form m,form t,shared_mentions]

theorem sibling_authorization (leaf : Nat → Nat → Bool) (sig : Fin n → Decl)
    (blocks : List (Block n)) (admitted : ∀ b ∈ blocks, checked sig b)
    (roots : List (Fin n)) (granted : Fin n → Prop)
    (permitted : ∀ v ∈ assumptions (edges leaf sig) roots (isAssumption sig), granted v)
    (run : WithSiblings (edges leaf sig) roots (siblings blocks) i)
    (opaqueAtEnd : isAssumption sig i = true) : granted i := by
  -- A generated sibling might itself be absent from the scanned roots.
  -- Its outgoing edges still have an ordinary reachable representative.
  have path : Reach (edges leaf sig) roots i ∨
      (isAssumption sig i = false ∧ ∃ t, Reach (edges leaf sig) roots t ∧
        ∀ k ∈ edges leaf sig i, k ∈ edges leaf sig t) := by
    clear opaqueAtEnd
    induction run with
    | root h => exact .inl (.root h)
    | step _ edge ih =>
      rcases ih with ok | ⟨_,t,ht,h⟩
      · exact .inl (.step ok edge)
      · exact .inl (.step ht (h _ edge))
    | siblingCall _ pair ih =>
      obtain ⟨b,hb,⟨a,rfl⟩,⟨d,rfl⟩⟩ := pair
      have form := admitted b hb
      refine Or.inr ⟨by simp [isAssumption,form d], ?_⟩
      rcases ih with ok | ⟨_,t,ht,h⟩
      · exact ⟨_,ok,fun k hk => (same_edges form d a k).mp hk⟩
      · exact ⟨t,ht,fun k hk => h k ((same_edges form d a k).mp hk)⟩
  rcases path with ok | ⟨impossible,_⟩
  · exact authorization _ _ _ granted permitted _ ok opaqueAtEnd
  · simp [impossible] at opaqueAtEnd

#print axioms tail_mentions
#print axioms shared_mentions
#print axioms sibling_authorization
end Omega.FamilyType.Grants
