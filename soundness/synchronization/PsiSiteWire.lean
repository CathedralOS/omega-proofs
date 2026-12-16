import PsiSiteBody
import PsiSitePrefix
import PsiSiteTables

namespace Omega.Synchronization.Compiler.SiteWire
open ExitWire

-- module_wire/storage/unoptimized_behavior_wire.rs records invocation
-- sites before optimization. Only crashes have no operation or edge ID.
-- An invocation in this table never supplies executable code.
private def invocation : Read Invocation := do
  let kind ← byte
  let blockId ← word64
  need (blockId > 0) "missing behavior block"
  if kind == 3 then
    discard flag -- trap or abort, both terminal errors in control
    return ⟨blockId,0,.abort⟩
  let role ← byte
  let id ← word64
  let target ← word64
  need (id > 0 && target > 0) "missing invocation identity"
  let action ← match kind, role with
    | 0, 0 => pure (Control.Site.call target)
    | 1, 0 => pure (.slot target false)
    | 1, 1 => pure (.slot target true)
    | _, _ => throw "unsupported behavior operation or invocation role"
  return ⟨blockId,id,action⟩

def behaviors : Read (Array (List Invocation)) := do
  let n ← count
  need (n > 0) "missing behavior table"
  let mut rows := #[]
  for i in [0:n] do
    need ((← word64) == i+1) "unexpected behavior ID"
    let mut calls := []
    for _ in [0:(← count)] do calls := (← invocation) :: calls
    rows := rows.push calls.reverse
  return rows

-- Start at byte zero and reach the real machine list by consuming the
-- preceding tables. The cursor limit is the end of PSITERM. Neither
-- caller-supplied offsets nor searches for plausible byte patterns enter
-- this projection. The decoder of the remaining module fields is trusted.
def providerSection (kind : CallGraph.Profile) :
    Read (ServiceWire.Providers × Bool × Array (List Invocation)) := do
  let (spans,exitCatalog,selections) ← prefixTables kind
  let expected ← behaviors
  let rows ← candidates spans
  return (⟨selections,rows⟩,exitCatalog,expected)

def providers? (kind : CallGraph.Profile) (pub : ByteArray) : Option ServiceWire.Providers :=
  match (providerSection kind).run ⟨pub,0,pub.size,0⟩ with
  | .ok ((inventory,_),_) => some inventory
  | .error _ => none

-- Without a Build, only the independent, reconciled boundary reader
-- can distinguish the two-exit catalog from an empty one. The provider
-- rows themselves never select the policy. For a multi-target exit
-- package, check each inactive row and require unique known targets.
-- ServiceAdmission separately requires the exact ordered Build roster.
def providerPolicy (kind : CallGraph.Profile) (exits : Bool) (r : ServiceWire.Providers) : Prop :=
  match kind with
  | none => r = (if exits then ServiceWire.expectedProviders .exit [] else ⟨[],[]⟩)
  | some .exit =>
    let ts := r.selections.map (·.target)
    ts.Nodup ∧ (∀ t ∈ ts, t ∈ ["linux_x86_64","windows_x86_64","windows_arm64",
      "linux_arm64","macos_arm64","macos_x86_64"]) ∧ r = ServiceWire.expectedProviders .exit ts
  | some p => r = ServiceWire.expectedProviders p []

instance (kind exits r) : Decidable (providerPolicy kind exits r) := by
  cases kind with
  | none => unfold providerPolicy; infer_instance
  | some p => cases p <;> unfold providerPolicy <;> infer_instance

def machineSection (kind : CallGraph.Profile) : Read (Array (List Invocation)) := do
  let (providers,exitCatalog,expected) ← providerSection kind
  need (decide (providerPolicy kind exitCatalog providers)) "unexpected provider selections or candidates"
  machineTables
  need ((← count) == expected.size) "different number of executable machines"
  return expected

def descriptionsFor (storage : Bool) (expected : Array (List Invocation)) : Read (List Control.Description) := do
  let mut descriptions := []
  for i in [0:expected.size] do
    let (m,sites) ← machineFor storage (i+1)
    let some row := expected[i]? | throw "missing invocation table"
    need (decide (row = sites)) s!"changed executable calls in machine {i+1}"
    descriptions := m :: descriptions
  return descriptions.reverse

def descriptions := descriptionsFor false

def read (kind : CallGraph.Profile) : Read (List Control.Description) := do
  descriptions (← machineSection kind)

def decode? (kind : CallGraph.Profile) (pub : ByteArray) : Option (List Control.Description) :=
  match (read kind).run ⟨pub,0,pub.size,0⟩ with
  | .error _ => none
  | .ok (ms,_) => some ms

def check (kind : CallGraph.Profile) (pub : ByteArray) (ms : List Control.Description) : Bool :=
  decide (decode? kind pub = some ms)

end Omega.Synchronization.Compiler.SiteWire
