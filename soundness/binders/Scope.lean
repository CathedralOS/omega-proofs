namespace Omega.Scope

-- An edge records how many variables a constructor binds in that child.
-- The mutually inductive forest permits every finite constructor arity.
mutual
  inductive Tree where
    | var (index : Nat)
    | node (children : Children)
  inductive Children where
    | nil
    | cons (binders : Nat) (child : Tree) (tail : Children)
end

-- Index zero names the innermost binder. A term is scoped at depth d
-- when every variable has a binder there or inside the term.
mutual
  def Scoped (depth : Nat) : Tree → Prop
    | .var i => i < depth
    | .node children => ScopedChildren depth children
  def ScopedChildren (depth : Nat) : Children → Prop
    | .nil => True
    | .cons n child tail => Scoped (depth + n) child ∧ ScopedChildren depth tail
end

-- This version represents an absent Rust u32 summary as none. Missing
-- information propagates to the parent even when the parent introduces a binder.
mutual
  def required (limit : Nat) : Tree → Option Nat
    | .var i => if i < limit then some (i + 1) else none
    | .node children => childrenRequired limit children
  def childrenRequired (limit : Nat) : Children → Option Nat
    | .nil => some 0
    | .cons n child tail => do
      let r ← required limit child
      let s ← childrenRequired limit tail
      return max (r - n) s
end

mutual
  theorem required_exact (limit depth r : Nat) (t : Tree) (ok : required limit t = some r) :
      r ≤ depth ↔ Scoped depth t := by
    cases t with
    | var i =>
      simp only [required] at ok
      split at ok
      · cases ok
        exact Nat.succ_le_iff
      · contradiction
    | node children => exact children_exact limit depth r children ok
  theorem children_exact (limit depth r : Nat) (xs : Children) (ok : childrenRequired limit xs = some r) :
      r ≤ depth ↔ ScopedChildren depth xs := by
    cases xs with
    | nil =>
      cases ok
      exact ⟨fun _ => True.intro, fun _ => Nat.zero_le _⟩
    | cons n child tail =>
      cases h : required limit child with
      | none => simp [childrenRequired, h] at ok
      | some l =>
        cases k : childrenRequired limit tail with
        | none => simp [childrenRequired, h, k] at ok
        | some s =>
          simp [childrenRequired, h, k] at ok
          subst r
          change _ ↔ Scoped (depth + n) child ∧ ScopedChildren depth tail
          rw [← required_exact limit (depth+n) l child h, ← children_exact limit depth s tail k]
          omega
end

-- The optimization skips both shifting and substitution for closed subtrees.
-- A variable at the cutoff is free and will not be skipped.
mutual
  def remap (leaf : Nat → Nat → Tree) (depth : Nat) : Tree → Tree
    | .var i => if i < depth then .var i else leaf depth i
    | .node children => .node (remapChildren leaf depth children)
  def remapChildren (leaf : Nat → Nat → Tree) (depth : Nat) : Children → Children
    | .nil => .nil
    | .cons n child tail => .cons n (remap leaf (depth+n) child) (remapChildren leaf depth tail)
end

mutual
  theorem scoped_unchanged (f : Nat → Nat → Tree) (d : Nat) (t : Tree) (h : Scoped d t) :
      remap f d t = t := by
    cases t with
    | var i => exact ite_eq_left h
    | node xs => exact congrArg Tree.node (scoped_children_unchanged f d xs h)
  theorem scoped_children_unchanged (f : Nat → Nat → Tree) (d : Nat) (xs : Children)
      (h : ScopedChildren d xs) : remapChildren f d xs = xs := by
    cases xs with
    | nil => rfl
    | cons n child tail =>
      simp only [remapChildren, scoped_unchanged f (d+n) child h.1,
        scoped_children_unchanged f d tail h.2]
end

theorem cached_skip_sound (f : Nat → Nat → Tree) (limit depth r : Nat) (t : Tree)
    (recorded : required limit t = some r) (skip : r ≤ depth) : remap f depth t = t :=
  scoped_unchanged f depth t ((required_exact limit depth r t recorded).mp skip)

-- TermArena::insert folds each child's summary into a running maximum.
def accumulate (limit acc : Nat) : Children → Option Nat
  | .nil => some acc
  | .cons n child tail => do
    let l ← required limit child
    accumulate limit (max acc (l - n)) tail

theorem accumulate_exact (limit : Nat) (xs : Children) (acc : Nat) :
    accumulate limit acc xs = (childrenRequired limit xs).map (max acc) := by
  cases xs with
  | nil => simp [accumulate, childrenRequired]
  | cons n child tail =>
    cases h : required limit child with
    | none => simp [h, accumulate, childrenRequired]
    | some l =>
      simp [accumulate, childrenRequired, h]
      rw [accumulate_exact limit tail]
      cases childrenRequired limit tail <;> simp [Nat.max_assoc]

#print axioms required_exact
#print axioms cached_skip_sound
#print axioms accumulate_exact
end Omega.Scope
