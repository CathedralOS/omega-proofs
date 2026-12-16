import PsiSiteExecution

namespace Omega.Synchronization.Compiler.ProviderSafety
open Hosted Hosted.Link Serial Mandatory

-- One policy-independent proof for all ordinary service snapshots.
-- A dormant import cannot be reached, even through a saved return PC.
def Classified (grants : Bindings) (actions : List (Nat × Cursor.Action)) : Prop :=
  ∀ r ∈ grants, r.2.1 = 253 ∨
      (r.1 % 2 = 0 ∧ (r.1 / 2, Control.action (grants) (.slot (r.1 / 2) false)) ∈ actions)

instance (g a) : Decidable (Classified g a) := by unfold Classified; infer_instance

variable {grants : Bindings} {actions : List (Nat × Cursor.Action)}
    {inactive : List Nat} {instruction : Cursor.PC → Option Control.Site}

private theorem classify (known : Classified grants actions) {id : Nat} {exit : Bool}
    (supported : Control.action (grants) (.slot id exit) ≠ .opaque)
    (active : Control.action (grants) (.slot id exit) ≠ .unbound id) :
    exit = false ∧ (id, Control.action (grants) (.slot id exit)) ∈ actions := by
  generalize found : (grants).lookup (Control.slotKey id exit) = row
  cases row with
  | none => simp [Control.action,Control.resolvedAction,found] at supported
  | some pair =>
    obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp found
    have mem : (Control.slotKey id exit,pair) ∈ grants := by rw [eq]; simp
    rcases known _ mem with dormant | ⟨even,action⟩
    · obtain ⟨fact,machine⟩ := pair
      change fact = 253 at dormant
      subst fact
      simp only [Control.action,Control.resolvedAction,found] at supported active
      split at supported
      · contradiction
      next validRow =>
        have yes : valid (Control.slotKey id exit) 253 machine = true := by simpa using validRow
        have zero : machine = 0 := by
          unfold valid at yes
          split at yes <;> simp_all
        subst machine
        simp [yes] at active
    · cases exit <;> simp [Control.slotKey] at even action ⊢
      exact action

variable {q : Request}
    {bs : List Body} {offers : Offers} {catalog : List Nat} {table : Bindings}
    {live : Nat → Bool} {capture : Option Installation}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {ms : List Control.Description} {vm : List Vm.Lowered}

theorem all_runs (env : Environment) (control : Control.check c ms vm = true)
    (known : Classified grants actions)
    (unselected : ∀ id ∈ inactive, live id = false)
    (fetch : ∀ pc, Cursor.fetch (Control.link table ms) pc =
      (instruction pc).map (Control.action grants)) :
    let code := Control.link table ms
    Vm.Reach c env code (Cursor.initial code c.val.entry) ∧
    ∀ s, Vm.Reach c env code s →
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered ∧
      ∀ pc ∈ s.pc :: s.saved, pc.machine ∉ inactive ∧
        ∃ op, instruction pc = some op ∧
          (∃ site, Vm.accepted code pc site = true) ∧
          (∀ site, Vm.accepted code pc site = true →
            Vm.fetch code pc site = some (Control.action (grants) op)) ∧
          (∀ id exit, op = .slot id exit →
            exit = false ∧ (id,Control.action (grants) op) ∈ actions) := by
  let code := Control.link table ms
  refine ⟨Vm.run_iff.mpr (Vm.manifest_iff.mp (Control.start control)).2, ?_⟩
  intro s path
  obtain ⟨_,_,_,_,proper,safe,noReentry⟩ := Vm.run_safe path
  refine ⟨proper,safe,noReentry,?_⟩
  intro pc member
  have cursor := Vm.run_refines path
  obtain ⟨admit,valid,run⟩ := Cursor.run_refines cursor
  have exec := Mandatory.run_refines run
  have graph := Hosted.refines policy_reviewed (execution_admitted exec).2.2
  have callable := (stack_refines policy_reviewed exec).1 _ (List.mem_map_of_mem (f := Cursor.PC.machine) member)
  have active := Serial.included graph callable
  have ready : Cursor.ready code pc = true := by
    rcases List.mem_cons.mp member with rfl | saved
    · exact valid.1
    · exact valid.2.1 _ saved
  obtain ⟨site,_,_,accepted,_⟩ := Vm.manifest_available admit ((Bool.and_eq_true _ _).mp control).2 ready
  obtain ⟨actual,found⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨op,read,eq⟩ := Option.map_eq_some_iff.mp ((fetch pc).symm.trans found)
  subst actual
  refine ⟨?_,op,read,⟨site,accepted⟩,fun _ validSite => (Vm.fetch_exact admit validSite).trans found,?_⟩
  · intro bad
    rw [unselected pc.machine bad] at active
    contradiction
  · rintro id exit rfl
    apply classify known
    · intro bad
      rw [bad] at found
      exact Bool.noConfusion (admit.symm.trans (Cursor.opaque_refused found))
    · intro bad
      exact Cursor.unbound_unreachable cursor member id (found.trans (congrArg some bad))

#print axioms all_runs

end Omega.Synchronization.Compiler.ProviderSafety
