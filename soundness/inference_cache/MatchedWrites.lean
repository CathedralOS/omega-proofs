import SessionInference

namespace Omega.Strengthening.Runtime.MatchedWrites
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck CallTrace

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {scopes : Nat → Option Locals} {limit : Nat}

abbrev History (read : Reader) (v : View ids) (ds : List (DeclRow (Fin ids.length)))
    (limit : Nat) (scopes : Nat → Option Locals) := PhysicalHistory v ds (signature (v.graph ds)) limit scopes read

def Valid (read : Reader) (v : View ids) (ds : List (DeclRow (Fin ids.length))) (limit : Nat)
    (scopes : Nat → Option Locals) (w : Write Locals Key) :=
  RecordedRequest v ds limit scopes w.request ∧
  RecordedTyping ids read (signature (v.graph ds)) w.request.context w.request.term w.child

-- Every outstanding miss carries the history at its own entry. At return,
-- the caller obtains the child's updated table while the saved entry still
-- identifies which misses and hits that child could have encountered.
theorem paired_writes (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (paired : Paired pending initial events final results)
    (past : History read v ds limit scopes initial)
    (saved : ∀ o ∈ pending, History read v ds limit scopes o.initial ∧ o.initial o.request.key = none)
    (localReturn : ∀ r ∈ results, Nonempty (SessionInference.FreshReturn read v pre ds limit scopes r)) :
    History read v ds limit scopes final ∧
    ∀ w ∈ stores events, Valid read v ds limit scopes w := by
  induction paired with
  | done => exact ⟨past,by simp [stores]⟩
  | hit _ _ ih => exact ih past saved localReturn
  | miss absent _ ih =>
    apply ih past _ localReturn
    intro o mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact ⟨past,absent⟩
    · exact saved _ earlier
  | store tail ih =>
    obtain ⟨invoked⟩ := localReturn _ (List.mem_cons_self ..)
    obtain ⟨earlier,absent⟩ := saved _ (List.mem_cons_self ..)
    have good := SessionInference.returned_typing live packed invoked earlier absent
    have after := (RecursiveInference.WritesFrom.store .same good.1 good.2).history past
    obtain ⟨last,older⟩ := ih after (fun o mem => saved o (List.mem_cons_of_mem _ mem))
      (fun r mem => localReturn r (List.mem_cons_of_mem _ mem))
    exact ⟨last,fun w mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ good) (older w)⟩

-- Records are computed from the accepted scheduler execution. Only the
-- physical primitive results for those matched calls are supplied separately.
def Returns (read : Reader) (v : View ids) (pre : List DeclarationEntry) (ds : List (DeclRow (Fin ids.length)))
    (limit : Nat) (scopes : Nat → Option Locals) (initial : Table Key) (events : List (Event Key Locals Key)) : Prop :=
  ∀ rs, collect [] initial events = some rs →
    ∀ r ∈ rs, Nonempty (SessionInference.FreshReturn read v pre ds limit scopes r)

theorem from_execution (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (ran : Execution p (.ready script ctx initial) final hist events) (past : History read v ds limit scopes initial)
    (returns : Returns read v pre ds limit scopes initial events) :
    Exec p (.ready script ctx initial) final hist ∧ History read v ds limit scopes final ∧
    ∀ w ∈ hist, Valid read v ds limit scopes w := by
  obtain ⟨rs,paired,found,_⟩ := ready_pairs ran
  obtain ⟨last,writes⟩ := paired_writes live packed paired past (by simp) (returns rs found)
  exact ⟨(original ran).1,last,fun w mem => writes w (List.mem_reverse.mp ((original ran).2 ▸ mem))⟩

#print axioms paired_writes
#print axioms from_execution
end Omega.Strengthening.Runtime.MatchedWrites
