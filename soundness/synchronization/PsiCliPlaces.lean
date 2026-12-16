import PsiCliStorage

namespace Omega.Synchronization.Compiler.CliPlaces
open CliStorage (Key)

-- A segment models the complete encoded segment, including its kind.
-- Prove the order in which the lowering appends a leaf-to-root trace.
def appendPath (capacity : Nat) (out : List Nat) : List Nat → Option (List Nat)
  | [] => some out
  | x :: xs =>
    if capacity ≤ out.length then none else appendPath capacity (out ++ [x]) xs

theorem append_exact {capacity : Nat} {out reversed result : List Nat}
    (fits : out.length ≤ capacity)
    (ok : appendPath capacity out reversed.reverse = some result) :
    result = out ++ reversed.reverse ∧ result.length ≤ capacity ∧
    result.drop out.length = reversed.reverse := by
  suffices ∀ trace : List Nat, ∀ output : List Nat, output.length ≤ capacity →
      appendPath capacity output trace = some result →
      result = output ++ trace ∧ result.length ≤ capacity by
    obtain ⟨a,b⟩ := this _ _ fits ok
    exact ⟨a,b,by simp [a]⟩
  intro trace
  induction trace with
  | nil =>
    intro output h eq
    simp [appendPath] at eq
    subst output
    exact ⟨by simp,h⟩
  | cons x xs ih =>
    intro output h eq
    simp only [appendPath] at eq
    split at eq
    · contradiction
    next n =>
      obtain ⟨resultEq,bound⟩ := ih (output ++ [x]) (by simp; omega) eq
      exact ⟨by simpa using resultEq,bound⟩

-- Access and the field's own storage declaration survive the projection.
-- A stored view must belong to this application, even for a direct type.
structure Field where
  root : Nat
  storage : Nat
  application : Nat
  storedViewOwner : Option Nat
  writable : Bool
  path : List Nat

def loan (capacity first : Nat) (mutableLoan : Bool) (f : Field) : Option (Key × Nat) :=
  let sameOwner := match f.storedViewOwner with
    | none => true
    | some owner => f.application != 0 && owner == f.application
  if f.root != 0 && f.storage != 0 && (!mutableLoan || f.writable) && sameOwner &&
     f.path.length ≤ 16 && first ≤ capacity && f.path.length ≤ capacity - first
  then some ((f.root,f.path.reverse),f.storage)
  else none

theorem loan_exact {capacity first borrow f k storage}
    (ok : loan capacity first borrow f = some (k,storage)) :
    k = (f.root,f.path.reverse) ∧ storage = f.storage ∧ f.root ≠ 0 ∧ storage ≠ 0 ∧
    (borrow = true → f.writable = true) ∧ first + k.2.length ≤ capacity ∧
    ∀ owner, f.storedViewOwner = some owner → owner = f.application ∧ owner ≠ 0 := by
  cases h : f.storedViewOwner <;> simp [loan,h] at ok ⊢ <;> grind

def below (home cell : Key) : Prop := home.1 = cell.1 ∧ home.2 <+: cell.2

-- Exact self-replacement is a no-op in store_payload. Only the copying
-- branch needs the strict disjointness check, in both directions.
def separate (src dst : Key) : Prop := ¬below src dst ∧ ¬below dst src

theorem no_overlap {src dst : Key} (disjoint : separate src dst) (cell : Key)
    (input : below src cell) : ¬below dst cell := by
  intro output
  have roots := input.1.trans output.1.symm
  rcases List.prefix_or_prefix_of_prefix input.2 output.2 with left | right
  · exact disjoint.1 ⟨roots,left⟩
  · exact disjoint.2 ⟨roots.symm,right⟩

structure Cell where
  key : Key
  typeId : Nat
  identity : Nat
  deriving DecidableEq

-- Copy the suffix only after the exact depth check. Returning none
-- denotes a malformed event. No rollback of prior writes is assumed.
def rebase (maxDepth : Nat) (src dst : Key) (c : Cell) : Option Cell :=
  if (src.1 == c.key.1 && src.2.isPrefixOf c.key.2) &&
      dst.2.length + (c.key.2.length - src.2.length) ≤ maxDepth
  then some { c with key := (dst.1,dst.2 ++ c.key.2.drop src.2.length) }
  else none

theorem copy_exact {limit src dst cell copy}
    (ok : rebase limit src dst cell = some copy) :
    below src cell.key ∧ below dst copy.key ∧ copy.key.2.length ≤ limit ∧
    cell.key.2 = src.2 ++ copy.key.2.drop dst.2.length ∧
    copy.typeId = cell.typeId ∧ copy.identity = cell.identity := by
  simp [rebase] at ok
  obtain ⟨⟨⟨root,path⟩,fits⟩,rfl⟩ := ok
  refine ⟨⟨root,path⟩,⟨rfl,List.prefix_append ..⟩,?_,?_,rfl,rfl⟩
  · simpa using fits
  · simpa using (List.prefix_iff_eq_append.mp path).symm

theorem no_collapse {limit src dst a b ca cb}
    (aok : rebase limit src dst a = some ca)
    (bok : rebase limit src dst b = some cb) (same : ca.key = cb.key) : a.key = b.key := by
  obtain ⟨ra,_,_,pa,_⟩ := copy_exact aok
  obtain ⟨rb,_,_,pb,_⟩ := copy_exact bok
  exact Prod.ext (ra.1.symm.trans rb.1) (by rw [pa,pb,same])

-- The same retention rule applies to leaves, cases and views. For a
-- successful replacement keep all siblings and every source row, even
-- when both paths are in the same root.
def outside (dst k : Key) : Bool := !(dst.1 == k.1 && dst.2.isPrefixOf k.2)

theorem retained {α : Type} {src dst : Key} (key : α → Key) (rows : List α)
    (sep : separate src dst) (row : α) :
    (row ∈ rows.filter (fun r => outside dst (key r)) ↔ row ∈ rows ∧ ¬below dst (key row)) ∧
    (below src (key row) → row ∈ rows → row ∈ rows.filter (fun r => outside dst (key r))) := by
  have keep : row ∈ rows.filter (fun r => outside dst (key r)) ↔ row ∈ rows ∧ ¬below dst (key row) := by
    rw [List.mem_filter]
    apply and_congr_right
    intro _
    simp only [outside, below, Bool.not_eq_true', ← Bool.not_eq_true,
      Bool.and_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix]
  exact ⟨keep,fun here mem => keep.mpr ⟨mem,no_overlap sep _ here⟩⟩

theorem copied_loan {capacity borrow f src storage dst cell copy limit} {out encoded : List Nat}
    (ok : loan capacity out.length borrow f = some (src,storage))
    (bounds : out.length ≤ capacity)
    (disjoint : separate src dst)
    (moved : rebase limit src dst cell = some copy)
    (issued : appendPath capacity out f.path.reverse = some encoded) :
    encoded.drop out.length = src.2 ∧ ¬below dst cell.key ∧ ¬below src copy.key ∧
    copy.typeId = cell.typeId ∧ copy.identity = cell.identity := by
  obtain ⟨home,_,_⟩ := loan_exact ok
  obtain ⟨_,_,path⟩ := append_exact bounds issued
  obtain ⟨a,b,_,_,ty,ident⟩ := copy_exact moved
  exact ⟨by simpa [home] using path,no_overlap disjoint _ a,
    no_overlap (src := dst) (dst := src) ⟨disjoint.2,disjoint.1⟩ _ b,ty,ident⟩

#print axioms retained
#print axioms copied_loan
#print axioms append_exact
#print axioms loan_exact
#print axioms no_overlap
#print axioms copy_exact
#print axioms no_collapse
end Omega.Synchronization.Compiler.CliPlaces
