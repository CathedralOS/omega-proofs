import PsiSiteOp

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

private theorem step {α β : Type} {x : Read α} {f : α → Read β}
    {c stop : ExitWire.Cursor} {b : β}
    (ok : (x >>= f).run c = .ok (b,stop)) :
    ∃ a d, x.run c = .ok (a,d) ∧ (f a).run d = .ok (b,stop) := by
  rw [StateT.run_bind] at ok
  cases h : x.run c with
  | error => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨a,d⟩ := pair
    rw [h] at ok
    exact ⟨a,d,rfl,ok⟩

private theorem positive {id : Nat} {msg : String} {c d : ExitWire.Cursor} {u : Unit}
    (ok : (need (id > 0) msg).run c = .ok (u,d)) : id > 0 := by
  cases id with
  | zero => contradiction
  | succ => exact Nat.zero_lt_succ _

-- A successful read of any direct or boundary call retains the exact
-- positive destination from the eight bytes following its operation tag.
-- No source projection or observation of the call is assumed.
theorem call_target {c d stop : ExitWire.Cursor} {site : Control.Site} {kind : Nat}
    (ok : operationKind.run c = .ok (site,stop))
    (tagRead : byte.run c = .ok (kind,d))
    (call : kind ∈ [33,34,39,41,50,35]) :
    ∃ id e, word64.run d = .ok (id,e) ∧ id > 0 ∧
      site = if kind = 35 then .slot id false else .call id := by
  unfold operationKind at ok
  obtain ⟨_,_,h,ok⟩ := step ok
  rw [tagRead] at h
  cases h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at call
  rcases call with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    obtain ⟨id,e,w,ok⟩ := step ok
    obtain ⟨_,_,valid,ok⟩ := step ok
    refine ⟨id,e,w,positive valid,?_⟩
    repeat obtain ⟨_,_,_,ok⟩ := step ok
    cases ok
    rfl

-- Conversely, no other successful operation can produce a transfer.
theorem target_origin {c stop : ExitWire.Cursor} {site : Control.Site}
    (ok : operationKind.run c = .ok (site,stop))
    (transfer : ∃ id, site = .call id ∨ ∃ tail, site = .slot id tail) :
    ∃ k d, byte.run c = .ok (k,d) ∧ k ∈ [33,34,39,41,50,35] ∧
      ∃ id e, word64.run d = .ok (id,e) ∧ id > 0 ∧
        site = if k = 35 then .slot id false else .call id := by
  obtain ⟨k,d,tagRead,decoded⟩ := step ok
  have named : k ∈ [33,34,39,41,50,35] := by
    split at decoded <;> try simp
    all_goals
      repeat obtain ⟨_,_,_,decoded⟩ := step decoded
      try split at decoded
    all_goals
      repeat obtain ⟨_,_,_,decoded⟩ := step decoded
      cases decoded
      simp at transfer
  exact ⟨k,d,tagRead,named,call_target ok tagRead named⟩

#print axioms call_target
#print axioms target_origin

end Omega.Synchronization.Compiler.SiteWire
