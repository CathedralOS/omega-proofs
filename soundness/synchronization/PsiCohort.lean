import PsiManifest
import PsiControl
import PsiEntryNames

namespace Omega.Synchronization.Compiler.Cohort

open Hosted Hosted.Link Serial Mandatory
open Manifest (Identity)

-- The two fields compared by NativeRuntimePlan.matches_artifact. A usable
-- component roster and a complete synchronization scan are separate checks.
def matchesPlan (actual plan : Identity) : Bool :=
  actual.semantic == plan.semantic && actual.manifest == plan.manifest

theorem both {actual plan} : matchesPlan actual plan = true ↔ actual = plan := by
  cases actual
  cases plan
  simp [matchesPlan]

-- A run retains the canonical image and a fixed-width record. Check the
-- bytes themselves even if the digests agree. No digest injectivity axiom.
structure Retained where
  image : ByteArray
  record : ByteArray

def Retained.identity (r : Retained) : Identity :=
  ⟨r.record.extract 0 34, r.record.extract 34 66⟩

def agrees (pub : ByteArray) (actual : Identity) (r : Retained) : Bool :=
  r.image == pub && r.record.size == 66 && matchesPlan actual r.identity

def check (pub : ByteArray) (copies : List Retained) : Option Identity := do
  let actual ← Manifest.read? pub
  if !copies.isEmpty && copies.all (agrees pub actual) then some actual else none

variable {pub : ByteArray} {copies : List Retained} {id : Identity}

theorem checked : check pub copies = some id ↔
    Manifest.read? pub = some id ∧ copies ≠ [] ∧
    ∀ r ∈ copies, r.image = pub ∧ r.record.size = 66 ∧ id = r.identity := by
  cases h : Manifest.read? pub with
  | none => simp [check, h]
  | some actual =>
    simp [check, h, agrees, both, and_assoc]
    grind

-- A changed record or image in any position rules out the entire result.
theorem stale {r : Retained} (read : Manifest.read? pub = some id)
    (member : r ∈ copies)
    (bad : r.image ≠ pub ∨ r.record.size ≠ 66 ∨
      r.identity.semantic ≠ id.semantic ∨ r.identity.manifest ≠ id.manifest) :
    check pub copies = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro other ok
  obtain ⟨actual,_,all⟩ := checked.mp ok
  have same := Option.some.inj (actual.symm.trans read)
  obtain ⟨image,size,key⟩ := all r member
  simp [image,size,← key,same] at bad

-- Derive the complete byte decomposition for each retained image from
-- one computation over the publication. No claimed section offset is used.
theorem sections (ok : check pub copies = some id) :
    ∃ s, pub = s.encode ∧ Manifest.Supported s id.semantic ∧
      id.semantic = Manifest.semanticIdentity s.semantic ∧
      id.manifest = Manifest.publishedIdentity id.semantic s.debug s.publication ∧
      ∀ r ∈ copies, r.image = s.encode ∧ r.identity = id := by
  obtain ⟨actual,_,all⟩ := checked.mp ok
  obtain ⟨s,_,eq,valid,semantic,manifest⟩ := Manifest.exact actual
  exact ⟨s,eq,valid,semantic,manifest,fun r mem =>
    ⟨(all r mem).1.trans eq,(all r mem).2.2.symm⟩⟩

-- The receipt cannot authorize execution. Only the existing mandatory
-- certificate supplies the runnable installation and the live provider map.
theorem all_runs {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
    {cert : CertifiedPsi q bs offers catalog table capture live}
    {env : Environment} {stack state}
    (ok : check q.bytes copies = some id) (run : Run cert env stack state) :
    capture = some cert.val ∧ Manifest.read? cert.val.bytes = some id ∧
    (∀ r ∈ copies, r.image = cert.val.bytes ∧ r.identity = id) ∧
    (∀ alt proposed, Gate.replay q bs offers catalog alt cert.val proposed = true →
      ∀ k, table.lookup k = alt.lookup k) ∧
    state ≠ .internal ∧ state ≠ .reentered := by
  obtain ⟨read,_,all⟩ := checked.mp ok
  obtain ⟨_,held,bytes,_,_,_,unique,safe⟩ := run_safe run
  exact ⟨held, bytes ▸ read, fun r mem =>
    ⟨(all r mem).1.trans bytes,(all r mem).2.2.symm⟩, unique,safe⟩

-- Agreement among the reports, dispatches and VM alone cannot rule out
-- dropping the same dormant machines everywhere. Read the complete ordered
-- directory from the independent publication and bind the installed bodies.
def matchesDirectory (d : EntryNames.Names) (p : Installation) : Bool :=
  p.entry == d.entry && p.bodies.map Body.id == d.names.map Prod.fst

def checkRoster (pub : ByteArray) (programs : List Installation) : Bool :=
  match EntryNames.decode? pub with
  | none => false
  | some d => !programs.isEmpty && programs.all (matchesDirectory d)

theorem roster {programs : List Installation} :
    checkRoster pub programs = true ↔
    ∃ d, EntryNames.decode? pub = some d ∧ programs ≠ [] ∧
      ∀ p ∈ programs, p.entry = d.entry ∧ p.bodies.map Body.id = d.names.map Prod.fst := by
  cases h : EntryNames.decode? pub <;> simp [checkRoster, h, matchesDirectory]

theorem missing {programs : List Installation} {p : Installation} {d : EntryNames.Names}
    (read : EntryNames.decode? pub = some d) (mem : p ∈ programs)
    (bad : p.entry ≠ d.entry ∨ p.bodies.map Body.id ≠ d.names.map Prod.fst) :
    checkRoster pub programs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨e,decoded,_,all⟩ := roster.mp ok
  cases Option.some.inj (decoded.symm.trans read)
  exact bad.elim (fun h => h (all p mem).1) (fun h => h (all p mem).2)

theorem complete {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {ms : List Control.Description} {vm : List Vm.Lowered} {programs : List Installation}
    (env : Environment) (ok : Control.check c ms vm = true)
    (checkedRoster : checkRoster q.bytes programs = true) (mem : c.val ∈ programs) :
    ∃ d, EntryNames.decode? q.bytes = some d ∧ q.entry = d.entry ∧
      ms.map Control.Description.id = d.names.map Prod.fst ∧
      ms.map Control.Description.id = List.range' 1 d.names.length ∧
      ms.length = d.names.length := by
  obtain ⟨d,read,_,all⟩ := roster.mp checkedRoster
  obtain ⟨entry,ids⟩ := all c.val mem
  obtain ⟨_,_,_,selected,_⟩ := Mandatory.deadlock_free c.property env
  rw [(Control.inventory_ok env ok).2, List.map_map] at ids
  change ms.map Control.Description.id = d.names.map Prod.fst at ids
  exact ⟨d,read,selected.trans entry,ids,ids.trans (EntryNames.contiguous read),
    by simpa using congrArg List.length ids⟩

-- Paired control replay checks the images returned by the two installations.
-- The direct and saved live-set witnesses may differ. No ordering of the
-- provider bindings or injectivity of a digest is required.
theorem paired {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {left right : Bindings} {first second : Option Installation} {active other : Nat → Bool}
    {direct : CertifiedPsi q bs offers catalog left first active}
    {saved : CertifiedPsi q bs offers catalog right second other}
    {ms : List Control.Description} {vm : List Vm.Lowered} {a b : ByteArray}
    (env : Environment) (ok : Control.check direct ms vm = true)
    (same : matchesInstallation direct.val saved.val = true)
    (inventory : checkRoster q.bytes [direct.val,saved.val] = true)
    (records : check q.bytes [⟨direct.val.bytes,a⟩, ⟨saved.val.bytes,b⟩] = some id) :
    let x := Control.link left ms
    let y := Control.link right ms
    (∃ d, EntryNames.decode? q.bytes = some d ∧ q.entry = d.entry ∧
      ms.map Control.Description.id = d.names.map Prod.fst ∧
      ms.map Control.Description.id = List.range' 1 d.names.length ∧
      ms.length = d.names.length) ∧
    Manifest.read? q.bytes = some id ∧
    direct.val.bytes = q.bytes ∧ saved.val.bytes = q.bytes ∧
    (⟨direct.val.bytes,a⟩ : Retained).identity = id ∧ (⟨saved.val.bytes,b⟩ : Retained).identity = id ∧
    (∀ k, left.lookup k = right.lookup k) ∧ x = y ∧
    Vm.ManifestReach direct env x vm (Cursor.initial x direct.val.entry) ∧
    Vm.ManifestReach saved env y vm (Cursor.initial y saved.val.entry) ∧
    (∀ s, Vm.ManifestReach direct env x vm s ↔ Vm.ManifestReach saved env y vm s) ∧
    ∀ s, Vm.ManifestReach direct env x vm s ∨ Vm.ManifestReach saved env y vm s →
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨read,_,all⟩ := checked.mp records
  obtain ⟨eqA,_,idA⟩ := all ⟨direct.val.bytes,a⟩ (by simp)
  obtain ⟨eqB,_,idB⟩ := all ⟨saved.val.bytes,b⟩ (by simp)
  obtain ⟨_,slots,code,start,equiv,safe⟩ := Control.paired_runs env ok same
  exact ⟨complete env ok inventory (by simp),read,eqA,eqB,idA.symm,idB.symm,slots,code,Control.start ok,start,equiv,
    fun s path => safe s (path.elim (equiv s).mp (fun h => h))⟩

#print axioms both
#print axioms checked
#print axioms stale
#print axioms sections
#print axioms all_runs
#print axioms roster
#print axioms missing
#print axioms complete
#print axioms paired

end Omega.Synchronization.Compiler.Cohort
