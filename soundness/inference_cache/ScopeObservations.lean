import ScopeSession

namespace Omega.Strengthening.Runtime.ScopeObservations
open ScopeHistory ScopeSession

structure Sample where
  subject : Key
  bindings : List Key
  returned : Lookup

private def sameLookup (a b : Lookup) : Bool :=
  decide ((a.edges,a.active,a.number) = (b.edges,b.active,b.number))

private theorem matched (ok : sameLookup a b = true) : a = b := by
  cases a; cases b
  simpa [sameLookup] using ok

-- Reproduce the interner from its actual base binders. Equal lengths alone
-- would also allow a different base vector after a sibling returned.
def replay (base : List Key) (edges : Edges) (active : List (Key × Nat)) :
    List Sample → Option Edges
  | [] => some edges
  | s::ss =>
    let suffix := s.bindings.drop base.length
    if base ++ suffix = s.bindings ∧ sameLookup (lookup edges 0 active suffix) s.returned = true then
      replay base s.returned.edges s.returned.active ss
    else none

private theorem interpreted {obs : List Sample} (ordered : OrderedEdges edges)
    (chain : Chain edges [] active) (done : replay base edges active obs = some final) :
    (∃ tail, final = edges ++ tail) ∧
      ∀ s ∈ obs, ∃ suffix, s.bindings = base ++ suffix ∧ path final s.returned.number = some suffix := by
  induction obs generalizing edges active with
  | nil => cases done; exact ⟨⟨[],by simp⟩,by simp⟩
  | cons s ss ih =>
    simp only [replay] at done
    split at done <;> try contradiction
    rename_i accepted
    have law := root_lookup ordered chain (s.bindings.drop base.length)
    rw [matched accepted.2] at law
    obtain ⟨next,⟨first,generated⟩,localPath,nextChain⟩ := law
    obtain ⟨⟨last,kept⟩,others⟩ := ih next nextChain done
    refine ⟨⟨first ++ last,by simp [kept,generated,List.append_assoc]⟩,?_⟩
    intro sample seen
    rcases List.mem_cons.mp seen with rfl | rest
    · exact ⟨_,accepted.1.symm,kept ▸ path_kept _ last localPath⟩
    · exact others sample rest

theorem lookup_path (done : replay base [] [] obs = some final) (seen : s ∈ obs) :
    ∃ suffix, s.bindings = base ++ suffix ∧ path final s.returned.number = some suffix :=
  (interpreted (edges:=[]) (active:=[]) (by intro i e hit; cases hit) trivial done).2 s seen

-- This includes an open variable queried in the initial context. Its scope
-- number is zero and its binders are the whole base vector.
theorem same_scope (done : replay base [] [] obs = some final)
    (first : s ∈ obs) (second : t ∈ obs) (key : s.returned.number = t.returned.number) :
    s.bindings = t.bindings := by
  obtain ⟨x,hx,px⟩ := lookup_path done first
  obtain ⟨y,hy,py⟩ := lookup_path done second
  rw [key,py] at px
  exact hx.trans ((congrArg (base ++ ·) (Option.some.inj px).symm).trans hy.symm)

#print axioms lookup_path
#print axioms same_scope
end Omega.Strengthening.Runtime.ScopeObservations
