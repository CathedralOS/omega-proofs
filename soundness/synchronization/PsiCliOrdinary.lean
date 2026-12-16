import PsiCliSupplies

namespace Omega.Synchronization.Compiler.CliOrdinary
open Hosted Hosted.Link Serial CliPreflight CliRust

-- Data still free at entry to execute_installed_mode. The requested
-- canonical image supplies code, offers and completion declarations.
-- The instance supplies the effective providers, actual event rows,
-- entry, catalog and per-occurrence completion targets.
structure Frame where
  supplied : CliSupplies.Installation
  installation : Hosted.Installation
  exits : ExitLinks.Links

-- The requested artifact is immutable for the lifetime of the host.
-- A captured instance cannot supply its own code, offers or requirements.
def project (pub : ByteArray) (p : CliCode.Program) (f : Frame) : Option View := do
  guard (f.installation.bytes = pub)
  let d ← CliDispatch.exits pub
  let bindings ← CliSupplies.capture p f.supplied
  return ⟨f.installation,p.code,p.offers,bindings,ExitOrigin.expected p.code d,f.exits⟩

-- No ticket, proof-tool invocation, comparison with expected, execution
-- log or sponsor history occurs here. In particular readmission compares
-- the host's fresh selection against an arbitrary supplied installation.
def receive (pub : ByteArray) (f : Frame) : Option View := do
  let p ← (CliCode.decode pub).toOption
  guard (CliSupplies.readmit pub p f.supplied)
  project pub p f

variable {src : CliBuild.Inputs} {pub lock pin selector : ByteArray}
  {t : Ticket src pub lock pin} {f : Frame} {v : View}
  {inputs : CliInputs.Sources} {env : Environment} {live : Nat → Bool} {s : Cursor.Config}

-- This implication is BEFORE serial::Invocation::invoke. No predicate on
-- the safety or behavior of the guest figures in its hypotheses.
theorem before (proof : CliSupplies.Checked t) (prepared : receive pub f = some v) :
    f.supplied = proof.supplies ∧ CliInvocation.receiver t v = true := by
  obtain ⟨d,decl,links,_⟩ := (bound t).2.2.2.2.2.2.2.2.2
  simp only [receive,t.decoded,Except.toOption] at prepared
  by_cases ok : CliSupplies.readmit pub t.program f.supplied = true
  · obtain ⟨supplies,table⟩ := CliSupplies.exact t proof t.decoded ok
    by_cases same : f.installation.bytes = pub
    · simp [ok,project,same,decl,table,guard] at prepared
      subst v
      exact ⟨supplies,CliInvocation.realizes_iff.mpr ⟨same,rfl,rfl,links.symm,rfl⟩⟩
    · simp [ok,project,same,guard] at prepared
      contradiction
  · simp [ok,guard] at prepared
    contradiction

def Run (selector pub : ByteArray) (frame : Option Frame)
    (live : Nat → Bool) (env : Environment) : Cursor.Config → Prop :=
  CliInvocation.Run selector (frame.bind (receive pub)) live env

-- The entire run, including every resumption, keeps this same instance.
-- Both the pre-execution check and exact admission follow from a path,
-- even if the caller provides no view, entry or provider certificate.
theorem mandatory (proof : CliSupplies.Checked t) (sources : CliInputs.check inputs = true)
    {frame} (path : Run inputs.selector pub frame live env s) :
    ∃ f v, frame = some f ∧ f.supplied = proof.supplies ∧ receive pub f = some v ∧
      CliInvocation.receiver t v = true ∧ CliRust.admit t inputs (some v) = true ∧
      v = expected t ∧ s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨v,actual,_⟩ := CliInvocation.forced path
  obtain ⟨f,found,prepared⟩ := Option.bind_eq_some_iff.mp actual
  obtain ⟨same,checked⟩ := before proof prepared
  unfold Run at path
  rw [actual] at path
  obtain ⟨admitted,safe⟩ := CliInvocation.received sources checked path
  have unique := (CliRust.required admitted).2.2.1
  exact ⟨f,v,found,same,prepared,checked,admitted,Option.some.inj unique,safe⟩

def initial (proof : CliSupplies.Checked t) : Frame :=
  ⟨proof.supplies,t.cert.val,t.links⟩

theorem installed (proof : CliSupplies.Checked t) :
    receive pub (initial proof) = some (expected t) := by
  obtain ⟨_,_,_,image,_,_,_,_,_,d,decl,links,_⟩ := bound t
  simp [receive,initial,t.decoded,Except.toOption,CliSupplies.readmit,CliSupplies.agrees,proof.found,project,
    image,decl,proof.captured,expected,links,guard]

theorem equivalent (proof : CliSupplies.Checked t) (cursor : RustCursor.check selector = true) :
    Run selector pub (some (initial proof)) t.plan.live.contains env s ↔
      Cursor.Reach t.cert env t.code s := by
  simp only [Run,Option.bind_some,installed]
  exact CliInvocation.equivalent t cursor

#print axioms before
#print axioms mandatory
#print axioms installed
#print axioms equivalent
end Omega.Synchronization.Compiler.CliOrdinary
