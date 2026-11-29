import RecordedScheduler
import CheckTranscript

namespace Omega.Strengthening.Runtime.SchedulerCapture
open ArenaGrants StoredGraph CacheScope.Session RecursiveInference
open Omega.DriverFlow Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck

/-- A successful scheduler replay supplies the exact cache table, writes, and
    event journal. Physical interner returns and arena evidence must belong
    to that same journal before the public check can use it. -/
theorem of_accepted {ids : List Key} {read : Reader} {v : View ids}
    {pre : List DeclarationEntry} {ds : List (DeclRow (Fin ids.length))}
    {p : CheckTranscript.Operations σ} {host : Host Key Locals Key}
    {rules : RecordedScheduler.Rules} {w goal : Key} {observed : RecordedScheduler.Trace Key}
    {result : RecordedScheduler.Result Locals Key} {edges : ScopeHistory.Edges}
    (accepted : RecordedScheduler.accepts rules host w goal observed = some result)
    (scopes : PhysicalScopeReadback.Returns [] [] (PhysicalScopeReadback.requests result.events) edges)
    (arena : ArenaComparison.Evidence read v pre ds p.arena p.infer CheckTranscript.bindingLimit
      (RecordedScopes.calls result.events)) :
    ∃ c : CheckTranscript.Capture read v pre ds p w goal,
      c.journal = result.events ∧ c.finalTable = result.cursor.table ∧ c.writes = result.writes ∧
      c.edges = edges ∧ c.host = host := by
  obtain ⟨log,steps,events,scopeReturns⟩ :=
    PhysicalScopeDriver.record (RecordedScheduler.accepts_sound accepted) []
  exact ⟨{host := host, log := log, steps := steps, finalTable := result.cursor.table,
          writes := result.writes, edges := edges, scopeReturns := scopeReturns scopes,
          arenaCalls := events ▸ arena}, events, rfl, rfl, rfl, rfl⟩

#print axioms of_accepted
end Omega.Strengthening.Runtime.SchedulerCapture
