import PsiMandatory

namespace Omega.Synchronization.Compiler.Mandatory
open Hosted Hosted.Link Serial

-- A certificate owns its installation. All inputs to the mandatory decision
-- are indices, including the selected providers and the live-set witness.
abbrev CertifiedPsi (q : Request) (bs : List Body) (offers : Offers) (catalog : List Nat)
    (table : Bindings) (capture : Option Installation) (live : Nat → Bool) :=
  { p : Installation // launch q bs offers catalog table capture live = some p }

def certify (q : Request) (bs : List Body) (offers : Offers) (catalog : List Nat)
    (table : Bindings) (capture : Option Installation) (live : Nat → Bool) :
    Option (CertifiedPsi q bs offers catalog table capture live) :=
  match h : launch q bs offers catalog table capture live with
  | none => none
  | some p => some ⟨p, h⟩

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {table : Bindings} {capture : Option Installation} {live : Nat → Bool}

-- Erasing the proof returns precisely the mandatory decision, even on refusal.
theorem certify_exact :
    (certify q bs offers catalog table capture live).map Subtype.val =
      launch q bs offers catalog table capture live := by
  unfold certify
  split <;> simp_all

-- One quantum boundary in the hosted model. A step reads the captured
-- bodies directly. It cannot supply a replacement program on resume.
inductive Step (c : CertifiedPsi q bs offers catalog table capture live) (env : Environment) :
    List Nat → State → List Nat → State → Prop where
  | call {b : Body} {tail target} :
      b ∈ c.val.bodies → target ∈ b.calls →
      Step c env (b.id :: tail) .running (target :: b.id :: tail) .running
  | indirect {b target : Body} {tail} :
      b ∈ c.val.bodies → (111,10) ∈ b.rows → target ∈ c.val.bodies → target.candidate = true →
      Step c env (b.id :: tail) .running (target.id :: b.id :: tail) .running
  | transfer {b : Body} {tail target} :
      b ∈ c.val.bodies → target ∈ b.calls →
      Step c env (b.id :: tail) .running (target :: tail) .running
  | leave {callee caller rest} :
      Step c env (callee :: caller :: rest) .running (caller :: rest) .running
  | row {b : Body} {tail r s} :
      b ∈ c.val.bodies → r ∈ b.rows → targets env (decode r) s →
      Step c env (b.id :: tail) .running (b.id :: tail) s
  | pause {stack} : Step c env stack .running stack .paused
  | resume {stack} : Step c env stack .paused stack .running
  | poll {stack s} : env.descriptor s → Step c env stack .outside stack s

variable {c : CertifiedPsi q bs offers catalog table capture live} {env : Environment}
  {stack stack' : List Nat} {s s' : State}

theorem step_refines (before : Execution reviewed q c.val live env stack s)
    (move : Step c env stack s stack' s') :
    Execution reviewed q c.val live env stack' s' := by
  cases move with
  | call body edge => exact .call before body edge
  | indirect body row target candidate => exact .indirect before body row target candidate
  | transfer body edge => exact .transfer before body edge
  | leave => exact .leave before
  | row body member effect => exact .row before body member effect
  | pause => exact .pause before
  | resume => exact .resume before
  | poll allowed => exact .poll before allowed

inductive Run (cert : CertifiedPsi q bs offers catalog table capture live) (host : Environment) :
    List Nat → State → Prop where
  | start : Run cert host [cert.val.entry] .running
  | next {a u b v} : Run cert host a u → Step cert host a u b v → Run cert host b v

theorem run_refines (path : Run c env stack s) :
    Execution reviewed q c.val live env stack s := by
  induction path with
  | start =>
    obtain ⟨_, _, _, _, _, _, _, started, _⟩ := deadlock_free c.property env
    exact started
  | next _ move ih => exact step_refines ih move

theorem run_safe (path : Run c env stack s) :
    (certify q bs offers catalog table capture live).map Subtype.val = some c.val ∧
    capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
    catalog = c.val.descriptors ∧ c.val.bodies = bs.map (bind table) ∧
    (∀ alt proposed, Gate.replay q bs offers catalog alt c.val proposed = true →
      ∀ k, table.lookup k = alt.lookup k) ∧
    s ≠ .internal ∧ s ≠ .reentered := by
  obtain ⟨same, _, bytes, entry, order, bodies, unique, _, safe⟩ := deadlock_free c.property env
  exact ⟨certify_exact.trans c.property, same, bytes, entry, order, bodies, unique,
    safe _ _ (run_refines path)⟩

#print axioms run_refines
#print axioms run_safe
end Omega.Synchronization.Compiler.Mandatory
