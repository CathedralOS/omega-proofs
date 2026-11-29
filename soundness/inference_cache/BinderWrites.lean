import SessionCache

namespace Omega.Strengthening.CacheScope.Session
open ArenaGrants StoredGraph Omega.DriverFlow.Handles
open Omega.DriverFlow.Compiled (program)

-- An annotation is read at the caller's depth. Only its body child sees the
-- new binder. The handles returned by both children belong to that same graph.
inductive BinderRead (g : Graph) : Locals → Fin g.size → Fin g.size → Prop where
  | leaf : LeafRead g locals h k → BinderRead g locals h k
  | pi {locals : Locals} (A : Tm locals.depth) :
      get g h = .pi a b → readTerm g g.size locals.depth a = some A →
      BinderRead g locals a x → get g x = .sort i →
      BinderRead g ⟨locals.depth+1,.ext locals.ctx A⟩ b y → get g y = .sort j →
      get g k = .sort (max i j) → BinderRead g locals h k
  | lam {locals : Locals} (A : Tm locals.depth) :
      get g h = .lambda a b → readTerm g g.size locals.depth a = some A →
      BinderRead g locals a x → get g x = .sort i →
      BinderRead g ⟨locals.depth+1,.ext locals.ctx A⟩ b y →
      get g k = .pi a y → BinderRead g locals h k

private theorem sort_read {g : Graph} {n i : Nat} {h : Fin g.size} (eq : get g h = .sort i) :
    readTerm g g.size n h = some (.univ i) := read_exact.mpr (.sort eq)

theorem pi_writer {locals : Locals} (A : Tm locals.depth) (subject : get g h = .pi a b)
    (domain : readTerm g g.size locals.depth a = some A)
    (ia : TypedHandles g s locals a x) (domainSort : get g x = .sort i)
    (ib : TypedHandles g s ⟨locals.depth+1,.ext locals.ctx A⟩ b y)
    (bodySort : get g y = .sort j) (result : get g k = .sort (max i j)) :
    TypedHandles g s locals h k := by
    obtain ⟨_,_,da,dx,dt⟩ := ia
    obtain ⟨_,_,db,dy,bt⟩ := ib
    obtain rfl := Option.some.inj (da.symm.trans domain)
    obtain rfl := Option.some.inj (dx.symm.trans (sort_read domainSort))
    obtain rfl := Option.some.inj (dy.symm.trans (sort_read bodySort))
    exact ⟨_,_,read_exact.mpr (.pi subject (read_exact.mp da) (read_exact.mp db)),
      sort_read result,.pi dt .refl bt .refl⟩
theorem lambda_writer {locals : Locals} (A : Tm locals.depth) (subject : get g h = .lambda a b)
    (domain : readTerm g g.size locals.depth a = some A)
    (ia : TypedHandles g s locals a x) (domainSort : get g x = .sort i)
    (ib : TypedHandles g s ⟨locals.depth+1,.ext locals.ctx A⟩ b y) (result : get g k = .pi a y) :
    TypedHandles g s locals h k := by
    obtain ⟨_,_,da,dx,dt⟩ := ia
    obtain ⟨_,_,db,dy,bt⟩ := ib
    obtain rfl := Option.some.inj (da.symm.trans domain)
    obtain rfl := Option.some.inj (dx.symm.trans (sort_read domainSort))
    exact ⟨_,_,read_exact.mpr (.lam subject (read_exact.mp da) (read_exact.mp db)),
      read_exact.mpr (.pi result (read_exact.mp da) (read_exact.mp dy)),.lam dt .refl bt⟩

theorem binder_writer (evidence : BinderRead g locals h k) :
    TypedHandles g (signature g) locals h k := by
  induction evidence with
  | leaf leaf => exact leaf_writer leaf
  | pi A h a _ i _ j k x y => exact pi_writer A h a x i y j k
  | lam A h a _ i _ k x y => exact lambda_writer A h a x i y k

theorem inferred_from_binder_writes (past : History g (signature g) limit scopes initial)
    (wanted : Seen g limit scopes q)
    (run : Run Compiled.operands program ⟨.infer q,[],initial⟩ ⟨.inferred k,[],final⟩ hist)
    (reads : ∀ w ∈ hist, Seen g limit scopes w.request ∧ BinderRead g w.request.context w.request.term w.child) :
    TypedHandles g (signature g) q.context q.term k :=
  inferred_result past wanted run fun w hw => ⟨(reads w hw).1, binder_writer (reads w hw).2⟩

#print axioms binder_writer
#print axioms inferred_from_binder_writes
end Omega.Strengthening.CacheScope.Session
