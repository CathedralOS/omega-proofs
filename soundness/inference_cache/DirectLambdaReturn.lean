import RecordedScheduler
import RuntimeSignature

namespace Omega.Strengthening.Runtime.DirectLambdaReturn
open ArenaGrants StoredGraph CacheScope.Session
open Omega.DriverFlow Omega.DriverFlow.Handles Omega.DriverFlow.RootCheck

-- A cache hit returns immediately; a miss returns at its Remember frame.
-- Use the original request's bindings in both cases.
def returns (es : List (CallTrace.Event Key (List Key) Key)) : List (List Key × Key × Key) :=
  es.filterMap fun
    | .hit bs q k => if bs = q.context then some (bs,q.term,k) else none
    | .store q k => some (q.context,q.term,k)
    | .miss .. => none

structure Comparison where
  role : String
  bindings : List Key
  left : Key
  right : Key
  carrier : Key
  deriving DecidableEq

def direct (samples : List (RecordedScheduler.Sample Key)) : List Comparison :=
  (samples.zip samples.tail).filterMap fun (before,after) =>
    match before.action, after.action, before.frames.head? with
    | .convert l r c, .converted true, some f => some ⟨f.name,before.bindings,l,r,c⟩
    | _,_,_ => none

private theorem exact_term {x y : Tm n} (first : Reads rd h (erase x)) (second : Reads rd h (erase y)) : x = y :=
  Option.some.inj (((scope_exact _ _ x).mpr rfl).symm.trans ((scope_exact _ _ y).mpr (unique_read first second)))

private theorem direct_equal {rules : RecordedScheduler.Rules} {host : Host Key (List Key) Key}
    {trace : RecordedScheduler.Trace Key} {q : Comparison}
    (accepted : RecordedScheduler.accepts rules host w goal trace = some result)
    (seen : q ∈ direct trace.samples) : q.left = q.right := by
  obtain ⟨⟨before,after⟩,adjacent,reported⟩ := List.mem_filterMap.mp seen
  dsimp only at reported
  split at reported
  · rename_i l r carrier frame start finish _
    cases reported
    exact (RecordedScheduler.direct_adjacent accepted adjacent start finish).1
  · cases reported

-- Both conversions in this checking path finish directly. Read the witness
-- and the requested Pi at their own handles. The body result comes from the
-- inference performed under the written annotation.
theorem checked
    {rules : RecordedScheduler.Rules} {host : Host Key (List Key) Key}
    {trace : RecordedScheduler.Trace Key} {result : RecordedScheduler.Result (List Key) Key}
    (accepted : RecordedScheduler.accepts rules host w goal trace = some result)
    (witnessRow : rd w = some (.lambda d b)) (goalRow : rd goal = some (.pi d' cod))
    (annotation : ⟨"Compared.Annotation",[],d,d',carrier⟩ ∈ direct trace.samples)
    (comparison : ⟨"Compared.Check",[d],k,cod,bodyCarrier⟩ ∈ direct trace.samples)
    (domainCall : ([],d,u) ∈ returns result.events) (bodyCall : ([d],b,k) ∈ returns result.events)
    (sortRow : Reads rd u (.univ level))
    (domainType : ∀ h t, ([],h,t) ∈ returns result.events → PhysicalTyping rd sig ⟨0,.empty⟩ h t)
    (bodyType : ∀ (A : Tm 0), Reads rd d (erase A) →
      ∀ h t, ([d],h,t) ∈ returns result.events → PhysicalTyping rd sig ⟨1,.ext .empty A⟩ h t) :
    CallTrace.Execution host (.ready (publicCheck w goal) [] (fun _ => none))
      result.cursor.table result.writes result.events ∧ CheckedHandles rd sig w goal := by
  have eqD : d = d' := direct_equal accepted annotation
  have eqB : k = cod := direct_equal accepted comparison
  obtain ⟨A,X,readA,readX,dom⟩ := domainType _ _ domainCall
  obtain ⟨body,T,readB,readT,typed⟩ := bodyType A readA _ _ bodyCall
  have eqX := exact_term readX (show Reads rd u (erase (.univ level : Tm 0)) from sortRow)
  subst X; subst d'; subst cod
  exact ⟨RecordedScheduler.accepts_sound accepted, .lam A body, .pi A T,
    .lam witnessRow readA readB,.pi goalRow readA readT,_,.lam dom .refl typed,_,.refl,.refl⟩

#print axioms checked
end Omega.Strengthening.Runtime.DirectLambdaReturn
