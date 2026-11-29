import ScopeHistory
import LeafCacheExecution

namespace Omega.Strengthening.Runtime.ScopeHistory.Example
open ArenaGrants StoredGraph CacheScope.Session Omega.DriverFlow.Handles

private abbrev a : Key := ⟨5,1⟩
private abbrev b : Key := ⟨4,1⟩
private abbrev x : Key := ⟨1,2⟩
private abbrev ids := [a,b,x]
private def read : Reader := fun h =>
  if h = a then some (.sort 0) else if h = b then some (.sort 1)
  else if h = x then some (.variable 0) else none

private def v : View ids := (reindex read ids).get (by decide)
private abbrev ctx : Locals := ⟨1,.ext .empty (.univ 0)⟩
private abbrev g := v.graph []

private def calls : LeafCache.Primitives Edges where
  required h _ := required read (fun _ => none) h
  scope hs edges := let (edges',i) := walk edges 0 hs; (i,edges')
  read h _ := read h
  shift _ _ _ := none
  insertSort l e := if l = 1 then some (b,e) else none
  instantiate h e := (.ok h,e)

-- A restored closed universe has no metadata. Under one binder the compiled
-- cache path writes at scope 1, misses at scope 0 and then hits at scope 1.
theorem missing_summary_scoped :
    CacheScope.graphBound g 4294967295 0 = some 0 ∧
    calls.required a [] = none ∧
    let q := LeafCache.request calls [a] ctx a []
    q.key = (1,a) ∧ registry v [] [] [(0,a)] 1 = some ctx ∧
    let ran := LeafCache.run calls [] [a] a (fun _ => none) []
    (ran.map (·.event)) = some (.stored b) ∧
    (ran.bind (fun r => r.table (0,a))) = none ∧
    (ran.bind (fun r => (LeafCache.run calls [] [a] a r.table r.heap).map (·.event))) = some (.hit b) := by
  rw [CacheScope.graphBound]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem restored_request_recorded :
    RecordedRequest v [] 4294967295 (registry v [] [] [(0,a)])
      (LeafCache.request calls [a] ctx a []) := by
  let hs : List (Fin ids.length) := [0]
  apply recorded (ids:=ids) (v:=v) (hs:=hs) (slots:=fun _ => none) (read:=read) (i:=0)
  · rfl
  · intro h r d present hit
    simp [required,present] at hit
  · rfl
  · rfl
  · rfl
  · intro _
    let ghost (i : Nat) := [some [],some [a]][i]?.join
    refine ⟨[(0,a)],[],ghost,[a],rfl,?_,rfl,?_,by decide,rfl,rfl⟩
    · intro i edge found
      cases i <;> simp at found
      cases found
      decide
    · intro i edge found
      cases i <;> simp at found
      cases found
      rfl

-- Missing metadata can classify a variable as open. A global claim about
-- that same physical row violates both the stored bound and the request law.
theorem cannot_promote_variable (scopes : Nat → Option Locals) :
    ¬ rowFits f (.variable 0) 0 ∧
    ¬ CacheScope.Session.Seen g 4294967295 scopes (⟨ctx,2,true,0⟩ : Request Locals (Fin g.size)) := by
  constructor
  · change ¬ (0 + 1 = (0 : Nat))
    decide
  · intro seen
    have flag := seen.1
    rw [CacheScope.graphBound] at flag
    contradiction

-- A later sibling gets a new ID and keeps the old path intact. The fixed
-- initial binding is read at both calls even though it is absent from edges.
example :
    let first := walk [] 0 [b]
    let sibling := walk first.1 0 [a]
    first.2 = 1 ∧ sibling.2 = 2 ∧
    registry v [] [a] sibling.1 first.2 = some ⟨2,.ext ctx.ctx (.univ 1)⟩ ∧
    registry v [] [a] sibling.1 sibling.2 = some ⟨2,.ext ctx.ctx (.univ 0)⟩ := by
  exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms missing_summary_scoped
#print axioms restored_request_recorded
#print axioms cannot_promote_variable
end Omega.Strengthening.Runtime.ScopeHistory.Example
