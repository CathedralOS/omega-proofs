import Table

namespace Omega.KeyTable

variable {P A K : Type}

/-- A finite derivation reads each ordered child from its stored row. -/
inductive Denotes (lookup : K → Option (Node P K)) : K → Tree P → Prop where
  | node {h row ts} (stored : lookup h = some row) (arity : row.children.length = ts.length)
      (edges : ∀ i (hi : i < row.children.length),
        Denotes lookup (row.children[i]) (ts[i]'(arity ▸ hi))) :
      Denotes lookup h (.node row.payload ts)

theorem Denotes.preserved {old next : K → Option (Node P K)} {h : K} {t : Tree P}
    (derivation : Denotes old h t) (keeps : ∀ k row, old k = some row → next k = some row) :
    Denotes next h t := by
  induction derivation with
  | node atRoot len _ ih => exact .node (keeps _ _ atRoot) len ih

theorem Denotes.unique {lookup : K → Option (Node P K)} {h : K} {t u : Tree P}
    (left : Denotes lookup h t) (right : Denotes lookup h u) : t = u := by
  induction left generalizing u with
  | @node h row ts found len _ ih =>
    cases right with
    | @node _ other ys hit otherLen edges =>
      rw [found] at hit
      cases Option.some.inj hit
      congr 1
      exact List.ext_getElem (len.symm.trans otherLen) (fun i hx _ =>
        ih i (len.symm ▸ hx) (edges i (len.symm ▸ hx)))

noncomputable def treeOf (lookup : K → Option (Node P K)) (h : K) : Option (Tree P) := by
  classical
  exact if hasTree : ∃ t, Denotes lookup h t then some hasTree.choose else none

theorem treeOf_eq {lookup : K → Option (Node P K)} {h : K} {t : Tree P} :
    treeOf lookup h = some t ↔ Denotes lookup h t := by
  classical
  unfold treeOf
  split
  next yes =>
    constructor
    · intro eq
      exact Option.some.inj eq ▸ yes.choose_spec
    · intro evidence
      exact congrArg some (yes.choose_spec.unique evidence)
  next no =>
    exact ⟨by simp, fun evidence => (no ⟨t,evidence⟩).elim⟩

private theorem map_tree_edges {lookup : K → Option (Node P K)} {hs : List K} {ts : List (Tree P)}
    (mapped : hs.mapM (treeOf lookup) = some ts) :
    ∃ len : hs.length = ts.length, ∀ i (hi : i < hs.length), Denotes lookup (hs[i]) (ts[i]'(len ▸ hi)) := by
  induction hs generalizing ts with
  | nil => simp at mapped; subst ts; exact ⟨rfl,by simp⟩
  | cons k ks ih =>
    cases first : treeOf lookup k with
    | none => simp [List.mapM_cons,first] at mapped
    | some v =>
      cases tail : ks.mapM (treeOf lookup) with
      | none => simp [List.mapM_cons,first,tail] at mapped
      | some vs =>
        simp [List.mapM_cons,first,tail] at mapped
        subst ts
        obtain ⟨len,edges⟩ := ih tail
        refine ⟨by simp [len],?_⟩
        intro i hi
        cases i with
        | zero => exact treeOf_eq.mp first
        | succ j => exact edges j (by simpa using hi)

/-- The Verus insertion theorem speaks only about raw row tokens and live handles. -/
structure StoredArena (P A K : Type) where
  lookup : A → K → Option (Node P K)
  insert : A → Node P K → Option (A × K)
  room : A → Nat
  available : ∀ a n, 0 < room a → ∃ a' h, insert a n = some (a',h)
  remaining : ∀ a n a' h, insert a n = some (a',h) → room a ≤ room a' + 1
  keeps : ∀ a n a' h k row, insert a n = some (a',h) → lookup a k = some row → lookup a' k = some row
  stores : ∀ a n a' h, insert a n = some (a',h) → lookup a' h = some n

noncomputable def StoredArena.structural (raw : StoredArena P A K) : Arena P A K where
  meaning := fun a => treeOf (raw.lookup a)
  insert := raw.insert
  room := raw.room
  available := raw.available
  remaining := raw.remaining
  keeps := by
    intro a n a' h k t inserted prior
    exact treeOf_eq.mpr ((treeOf_eq.mp prior).preserved (raw.keeps a n a' h · · inserted))
  stores := by
    intro a n a' h kids inserted mapped
    obtain ⟨len,edges⟩ := map_tree_edges mapped
    refine treeOf_eq.mpr (.node (raw.stores a n a' h inserted) len ?_)
    intro i hi
    exact (edges i hi).preserved (raw.keeps a n a' h · · inserted)

#print axioms StoredArena.structural

end Omega.KeyTable
