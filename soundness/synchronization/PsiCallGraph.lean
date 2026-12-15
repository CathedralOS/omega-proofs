import PsiCohort
import PsiServiceWire

namespace Omega.Synchronization.Compiler.CallGraph
open Hosted Hosted.Link Serial Mandatory

-- The proof scope groups references by caller. A declaration index is
-- neither a boundary ID nor a provider. Preserve order and duplicates
-- separately for direct invocations and boundary invocations.
abbrev Row := Nat × List Nat × List Nat
abbrev Graph := List Row
abbrev Profile := Option ServiceWire.Profile

def readPlan : Profile → ExitWire.Read ExitWire.ScopePlan
  | none => ExitWire.catalogPlan
  | some p => do
    let (_,scope,_) ← if p == .output then ExitWire.outputEnvelope else ExitWire.serviceEnvelope
    return scope.plan

def declarations (n k : Nat) :=
  (List.range' 1 k).map (fun id => (n+id,2,id)) ++
    (List.range' 1 n).map (fun id => (id,1,id))

def WellFormed (p : ExitWire.ScopePlan) : Prop :=
  let n := p.calls.length
  let total := p.callables.length
  n > 0 ∧ p.callables = declarations n (total - n) ∧
  p.calls.map Prod.fst = List.range' 1 n ∧
  p.calls.all (fun row => row.2.all fun id => 0 < id && id ≤ total) = true

instance (p) : Decidable (WellFormed p) := by unfold WellFormed; infer_instance

def project (p : ExitWire.ScopePlan) : Graph :=
  let n := p.calls.length
  p.calls.map fun (machine,ids) =>
    (machine, ids.filter (· ≤ n), (ids.filter (· > n)).map (· - n))

def decode? (kind : Profile) (pub : ByteArray) : Option Graph := do
  let .ok (p,_) := (readPlan kind).run ⟨pub,0,pub.size,0⟩ | none
  guard (WellFormed p)
  return project p

def boundary : Control.Site → Option Nat
  | .slot id _ => some id
  | _ => none

def targets (ms : List Control.Description) : Graph :=
  ms.map fun m =>
    let sites := m.blocks.flatMap Control.BlockData.sites
    (m.id, sites.filterMap Control.Site.direct, sites.filterMap boundary)

def check (kind : Profile) (pub : ByteArray) (ms : List Control.Description) :=
  decide (decode? kind pub = some (targets ms))

variable {kind : Profile} {pub : ByteArray} {ms other : List Control.Description}

theorem exact (ok : check kind pub ms = true) :
    ∃ p stop, (readPlan kind).run ⟨pub,0,pub.size,0⟩ = .ok (p,stop) ∧
      WellFormed p ∧ targets ms = project p := by
  unfold check decode? at ok
  split at ok
  next p stop read =>
    by_cases valid : WellFormed p
    · exact ⟨p,stop,read,valid,by simpa [guard, valid] using (of_decide_eq_true ok).symm⟩
    · simp [guard, failure, valid] at ok
  · contradiction

theorem changed (ok : check kind pub ms = true) (change : targets other ≠ targets ms) :
    check kind pub other = false := by
  have h := of_decide_eq_true ok
  simp [check,h,Ne.symm change]

-- No provider lookup can manufacture a direct call. In particular, a
-- resolved boundary transfer remains a bound action after linking.
def direct : Cursor.Action → Option Nat
  | .call id => some id
  | _ => none

theorem action (table : Bindings) (site : Control.Site) :
    direct (Control.action table site) = site.direct := by
  cases site <;> try rfl
  · simp [Control.action, Control.Site.direct]
    split <;> rfl
  · simp only [Control.action, Control.Site.direct, Control.resolvedAction]
    split <;> repeat' first | rfl | split

def linked (code : Cursor.Code) :=
  code.map fun m => (m.id, (m.blocks.flatMap Cursor.Block.ops).filterMap direct)

theorem preserved (table : Bindings) (descriptions : List Control.Description) :
    linked (Control.link table descriptions) =
      (targets descriptions).map fun row => (row.1,row.2.1) := by
  simp only [linked, Control.link, targets, List.map_map]
  apply List.map_congr_left
  intro m _
  simp [List.flatMap_map, List.filterMap_flatMap, List.filterMap_map, Function.comp_def, action]

-- Both installations use this graph for every execution covered by the
-- paired certificate. No premise mentions a trace or a visited machine.
theorem paired {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {left right : Bindings} {first second : Option Installation} {active otherLive : Nat → Bool}
    {d : CertifiedPsi q bs offers catalog left first active}
    {s : CertifiedPsi q bs offers catalog right second otherLive}
    {vm : List Vm.Lowered} {a b : ByteArray} {id : Manifest.Identity}
    (env : Environment) (ok : Control.check d ms vm = true)
    (same : matchesInstallation d.val s.val = true)
    (inventory : Cohort.checkRoster q.bytes [d.val,s.val] = true)
    (records : Cohort.check q.bytes [⟨d.val.bytes,a⟩, ⟨s.val.bytes,b⟩] = some id)
    (calls : check kind q.bytes ms = true) :
    let x := Control.link left ms
    let y := Control.link right ms
    decode? kind d.val.bytes = some (targets ms) ∧
    decode? kind s.val.bytes = some (targets ms) ∧
    linked x = (targets ms).map (fun row => (row.1,row.2.1)) ∧ linked x = linked y ∧
    (∀ k, left.lookup k = right.lookup k) ∧
    (∀ state, Vm.ManifestReach d env x vm state ↔ Vm.ManifestReach s env y vm state) ∧
    ∀ state, Vm.ManifestReach d env x vm state ∨ Vm.ManifestReach s env y vm state →
      state.stop ≠ some .badCode ∧ state.mode ≠ .internal ∧ state.mode ≠ .reentered := by
  obtain ⟨_,_,bytesD,bytesS,_,_,slots,code,_,_,equiv,safe⟩ :=
    Cohort.paired env ok same inventory records
  have decoded := of_decide_eq_true calls
  exact ⟨bytesD ▸ decoded, bytesS ▸ decoded, preserved left ms, congrArg linked code, slots,equiv,safe⟩

#print axioms exact
#print axioms changed
#print axioms action
#print axioms preserved
#print axioms paired

end Omega.Synchronization.Compiler.CallGraph
