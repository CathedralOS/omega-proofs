import StoredGraph

namespace Omega.Strengthening.Runtime
open ArenaGrants StoredGraph

-- The arena stores raw de Bruijn indices. A tree can be read before choosing
-- the local context in which inference will interpret its root.
inductive Tree where
  | var (index : Nat)
  | const (decl : Nat)
  | univ (level : Nat)
  | pi (A B : Tree)
  | lam (A body : Tree)
  | app (fn arg : Tree)
  deriving DecidableEq, Repr

def erase : Tm n → Tree
  | .var i => .var i.val
  | .const i => .const i
  | .univ l => .univ l
  | .pi A B => .pi (erase A) (erase B)
  | .lam A b => .lam (erase A) (erase b)
  | .app f a => .app (erase f) (erase a)

def scope (n : Nat) : Tree → Option (Tm n)
  | .var i => return .var (← handle n i)
  | .const i => some (.const i)
  | .univ l => some (.univ l)
  | .pi A B => return .pi (← scope n A) (← scope (n+1) B)
  | .lam A b => return .lam (← scope n A) (← scope (n+1) b)
  | .app f a => return .app (← scope n f) (← scope n a)

private theorem scope_erase (t : Tm n) : scope n (erase t) = some t := by
  induction t <;> simp_all [erase,scope,handle]

theorem scope_exact (n : Nat) (x : Tree) (t : Tm n) : scope n x = some t ↔ x = erase t := by
  refine ⟨?_, fun eq => eq ▸ scope_erase t⟩
  intro read
  induction x generalizing n with
  | var i =>
    by_cases h : i < n <;> simp_all [scope,handle]
    cases read; rfl
  | const i | univ i => cases read; rfl
  | pi A B ih jh | lam A B ih jh | app A B ih jh =>
    simp [scope,Option.bind_eq_some_iff] at read
    obtain ⟨_,ra,_,rb,rfl⟩ := read
    simp [erase,ih _ _ ra,jh _ _ rb]

-- Each ordered graph row already points into its prefix. Reading raw syntax
-- therefore terminates even if the root has free variable indices.
def treeAt (g : Graph) (h : Fin g.size) : Tree :=
  match g.sourceRow h with
  | .variable i => .var i
  | .constant i => .const i
  | .sort l => .univ l
  | .pi a b => .pi (treeAt g (widen h a)) (treeAt g (widen h b))
  | .lambda a b => .lam (treeAt g (widen h a)) (treeAt g (widen h b))
  | .apply a b => .app (treeAt g (widen h a)) (treeAt g (widen h b))
termination_by h.val
decreasing_by all_goals first | exact a.isLt | exact b.isLt

theorem scoped_tree (g : Graph) (h : Fin g.size) (n : Nat) :
    scope n (treeAt g h) = readTerm g g.size n h := by
  suffices aux : ∀ f, h.val < f → scope n (treeAt g h) = readTerm g f n h from aux _ h.isLt
  intro f
  induction f generalizing n h with
  | zero => omega
  | succ f ih =>
    intro lt
    rw [treeAt]
    cases row : g.sourceRow h <;> simp [scope,readTerm,StoredGraph.get,row] <;>
      rename_i a b <;>
      rw [ih (widen h a) _ (by have := a.isLt; simp [widen]; omega),
          ih (widen h b) _ (by have := b.isLt; simp [widen]; omega)]

theorem graph_readback (g : Graph) (h : Fin g.size) (t : Tm n) :
    readTerm g g.size n h = some t ↔ treeAt g h = erase t := by
  rw [← scoped_tree]; exact scope_exact ..

#print axioms scope_exact
#print axioms graph_readback
end Omega.Strengthening.Runtime
