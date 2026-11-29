import CheckFormedSound
import RecordedScopes

namespace Omega.Strengthening.Runtime.CheckSessionInference
open ArenaGrants StoredGraph CacheScope.Session OrdinaryInference RecursiveInference Omega.DriverFlow.Handles

variable {read : Reader} {ids : List Key} {v : View ids} {pre : List DeclarationEntry}
  {ds : List (DeclRow (Fin ids.length))} {core : Operations (σ × Table Key)}
  {cache : LeafCache.Primitives (Nat × σ)}

-- Rank each physical binder in lexical order, including repeated handles.
def ranks (ids : List Key) (xs : List Key) : Option (List (Fin ids.length)) :=
  xs.mapM (rank ids)

theorem bindings {Γ : Ctx n} (live : reindex read ids = some v) (ctx : CheckFormedSound.Bound read xs Γ)
    (ranked : ranks ids xs = some hs) :
    readBindings (v.graph ds) hs = some ⟨n,Γ⟩ := by
  induction ctx generalizing hs with
  | empty => cases ranked; rfl
  | @snoc xs n Γ h A prior row ih =>
    simp only [ranks,List.mapM_append,List.mapM_cons,List.mapM_nil] at ranked
    cases found : xs.mapM (rank ids) with
    | none => simp [found] at ranked
    | some earlier =>
      cases atKey : rank ids h with
      | none => simp [found,atKey] at ranked
      | some i =>
        simp [found,atKey] at ranked
        subst hs
        rw [read_bindings_snoc, ih found]
        have physical : Reads read ids[i.val] (erase A) := (rank_sound atKey) ▸ row
        simp [(physical_readback live ds i A).mp physical]

def infer (read : Reader) (ids : List Key) (pre : List DeclarationEntry) (core : Operations (σ × Table Key))
    (cache : LeafCache.Primitives (Nat × σ)) (events : List ScopeSession.Event) (depth : Nat)
    (s : Nat × σ × Table Key) (xs : List Key) (h : Key) := do
  let hs ← ranks ids xs
  scopeReplay read ids pre core cache (SessionInference.occurred events) depth hs h s

-- An embedded Check may enter inference with earlier entries from checking
-- the goal or an annotation. The same returned table is available to the next call.
private theorem inferred_with {Γ : Ctx n} (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (log : ScopeEvidence v ds scopes cache) (seen : log.seen = SessionInference.occurred events) (effects : Effects read v pre ds core)
    (changes : CacheChanges read v ds limit scopes core cache)
    (ctx : CheckFormedSound.Bound read xs Γ)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit scopes read s.2.2)
    (done : infer read ids pre core cache events depth s xs h = some (k,last)) :
    PhysicalTyping read (signature (v.graph ds)) ⟨n,Γ⟩ h k ∧
    PhysicalHistory v ds (signature (v.graph ds)) limit scopes read last.2.2 := by
  obtain ⟨hs,ranked,call⟩ := Option.bind_eq_some_iff.mp done
  have bound := bindings (ds:=ds) live ctx ranked
  obtain ⟨obs,writes⟩ := scoped_writes live packed effects changes log depth bound past (seen ▸ call)
  exact ⟨OrdinaryInference.typed live packed obs bound,writes.history past⟩

theorem inferred {Γ : Ctx n} (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (session : ScopeSession.Run base current events) (effects : Effects read v pre ds core)
    (changes : CacheChanges read v ds limit (ScopeHistory.registry v ds base current.edges) core cache)
    (ctx : CheckFormedSound.Bound read xs Γ)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit (ScopeHistory.registry v ds base current.edges) read s.2.2)
    (done : infer read ids pre core cache events depth s xs h = some (k,last)) :
    PhysicalTyping read (signature (v.graph ds)) ⟨n,Γ⟩ h k ∧
    PhysicalHistory v ds (signature (v.graph ds)) limit (ScopeHistory.registry v ds base current.edges) read last.2.2 :=
  inferred_with live packed (SessionInference.evidence live session) rfl effects changes ctx past done

theorem inferred_recorded {Γ : Ctx n} (live : reindex read ids = some v) (packed : projectDeclarations v pre = some ds)
    (collected : RecordedScopes.replay base [] [] events = some edges) (effects : Effects read v pre ds core)
    (changes : CacheChanges read v ds limit (ScopeHistory.registry v ds base edges) core cache)
    (ctx : CheckFormedSound.Bound read xs Γ)
    (past : PhysicalHistory v ds (signature (v.graph ds)) limit (ScopeHistory.registry v ds base edges) read s.2.2)
    (done : infer read ids pre core cache events depth s xs h = some (k,last)) :
    PhysicalTyping read (signature (v.graph ds)) ⟨n,Γ⟩ h k ∧
    PhysicalHistory v ds (signature (v.graph ds)) limit (ScopeHistory.registry v ds base edges) read last.2.2 :=
  inferred_with live packed (RecordedScopes.evidence live collected) rfl effects changes ctx past done

#print axioms inferred_recorded
#print axioms bindings
#print axioms inferred
end Omega.Strengthening.Runtime.CheckSessionInference
