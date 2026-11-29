import PhysicalScopeReadback

namespace Omega.Strengthening.Runtime.PhysicalScopeReadback
open ArenaGrants ScopeHistory ScopeSession

variable {before : Edges}

theorem authentic_complete (ret : PhysicalReturn before bs r) : authentic before bs r = true := by
  have unique : r.edges.Nodup := by
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj eq
    have left := ret.indexed (List.getElem?_eq_getElem hi)
    have right := ret.indexed (List.getElem?_eq_getElem hj)
    rw [eq] at left
    exact Nat.add_right_cancel (Option.some.inj (left.symm.trans right))
  simp only [authentic,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,List.contains_iff_mem,beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨unique,?_⟩,ret.retained⟩,ret.appended⟩,?_⟩,ret.bindingsMatch⟩,ret.lastId⟩
  · intro i
    exact ret.ordered i.val _ (List.getElem?_eq_getElem i.isLt)
  · have links := ret.activeSnapshot
    generalize r.active = active at links ⊢
    generalize (0 : Nat) = p at links ⊢
    induction active generalizing p with
    | nil => rfl
    | cons pair rest ih =>
      obtain ⟨key,id⟩ := pair
      exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr links.1,ih id links.2⟩

theorem authentic_iff : authentic before bs r = true ↔ Nonempty (PhysicalReturn before bs r) :=
  ⟨physical,fun ⟨ret⟩ => authentic_complete ret⟩

-- Each call extends the preceding physical snapshot. A call that retains
-- all edges can still return a different active scope or a different subject.
inductive Returns (base : List Key) : Edges → List Request → Edges → Prop where
  | done : Returns base prior [] prior
  | next {e : ScopeSession.Event} (hasBase : e.bindings.take base.length = base)
      (number : r.number = e.scope) (physical : PhysicalReturn prior (e.bindings.drop base.length) r)
      (tail : Returns base r.edges rest last) :
      Returns base prior ((term,e)::rest) last

-- Index by the actual samples too, so the executable readback checks every
-- subject label, full binding stack and returned record in order.
inductive Sampled (base : List Key) : Edges → List Request → List Sample → Edges → Prop where
  | done : Sampled base prior [] [] prior
  | next {e : ScopeSession.Event} (hasBase : e.bindings.take base.length = base)
      (number : r.number = e.scope) (physical : PhysicalReturn prior (e.bindings.drop base.length) r)
      (tail : Sampled base r.edges rest later last) :
      Sampled base prior ((term,e)::rest) (⟨term,e.bindings,r⟩::later) last

theorem verify_iff {rs : List Request} {ss : List Sample} :
    verify base before rs ss = some last ↔ Sampled base before rs ss last := by
  constructor
  · intro ok
    induction rs generalizing before ss with
    | nil =>
      cases ss with
      | nil => cases ok; exact .done
      | cons => contradiction
    | cons x xs ih =>
      obtain ⟨term,e⟩ := x
      cases ss with
      | nil => contradiction
      | cons s ss =>
        obtain ⟨subject,bindings,r⟩ := s
        simp only [verify] at ok
        split at ok
        · rename_i matched
          obtain ⟨rfl,rfl,pfx,num,cert⟩ := matched
          obtain ⟨ret⟩ := physical cert
          exact .next pfx num ret (ih ok)
        · contradiction
  · intro observed
    induction observed with
    | done => rfl
    | next pfx num ret tail ih => simpa [verify,pfx,num,authentic_complete ret] using ih

theorem Sampled.returns (observed : Sampled base before rs ss last) : Returns base before rs last := by
  induction observed with
  | done => exact .done
  | next pfx num ret tail ih => exact .next pfx num ret ih

theorem Returns.samples (observed : Returns base before rs last) :
    ∃ ss, verify base before rs ss = some last := by
  induction observed with
  | done => exact ⟨[],rfl⟩
  | next pfx num ret tail ih =>
    obtain ⟨later,checked⟩ := ih
    exact ⟨_,verify_iff.mpr (.next pfx num ret (verify_iff.mp checked))⟩

theorem verify_exists_iff : (∃ ss, verify base before rs ss = some last) ↔ Returns base before rs last :=
  ⟨fun ⟨_,ok⟩ => (verify_iff.mp ok).returns,Returns.samples⟩

-- A scope call can retain exactly the same table and numeric result. The two
-- observations still belong to different generations of the same subject slot.
theorem relabeled_samples_refused :
    let first : Key := ⟨7,1⟩
    let second : Key := ⟨7,2⟩
    let result : Lookup := ⟨[],[],0⟩
    let queries : List Request := [(first,⟨[],0⟩),(second,⟨[],0⟩)]
    let a : Sample := ⟨first,[],result⟩
    let b : Sample := ⟨second,[],result⟩
    verify [] [] queries [a,b] = some [] ∧ verify [] [] queries [b,a] = none := by
  exact ⟨rfl,rfl⟩

#print axioms relabeled_samples_refused
#print axioms authentic_iff
#print axioms verify_iff
#print axioms Returns.samples
#print axioms verify_exists_iff
end Omega.Strengthening.Runtime.PhysicalScopeReadback
