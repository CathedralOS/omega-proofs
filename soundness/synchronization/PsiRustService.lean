import PsiRustDispatch
import PsiServiceAdmission

namespace Omega.Synchronization.Compiler.RustCursor
open Hosted Hosted.Link Serial Mandatory

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {source : ByteArray} {build : ServiceBuild.Project} {ms : List Control.Description}
    {vm : List Vm.Lowered} {published installed : ExitLinks.Links}
    {env : Environment} {state : Cursor.Config} {pc : Cursor.PC}
    {id : Nat} {exit : Bool}

-- Preserve the lookup key as well as the action. Two host methods can
-- share a synchronization classification even though the grants differ.
theorem provider_at (src : check source = true) (control : Control.check c ms vm = true)
    (services : ServiceAdmission.check build q offers table ms published installed live = true)
    {plan : ServiceBuild.Plan} (plan_ok : ServiceBuild.extract build.source = some plan)
    (bodies : SiteWire.check (some (ServiceAdmission.profile plan)) q.bytes ms = true)
    (path : Reach source c env (Control.link table ms) state)
    (frame : pc ∈ state.pc :: state.saved)
    (read : SiteWire.instruction (some (ServiceAdmission.profile plan)) c.val.bytes pc =
      some (.slot id exit)) :
    let code := Control.link table ms
    let key := Control.slotKey id exit
    let profile := ServiceAdmission.profile plan
    let policy := ServiceAdmission.policy profile
    let action := Control.action policy (.slot id exit)
    (∃ row, table.lookup key = some row ∧ policy.lookup key = some row) ∧
    (exit = true ↔ id = profile.publicExit ∨ id = profile.publicExit + 1) ∧
    action ≠ .opaque ∧ (∀ n, action ≠ .unbound n) ∧
    (∃ site, Vm.accepted code pc site = true) ∧
    ∀ site, Vm.accepted code pc site = true → fetch source code pc site = some action := by
  obtain ⟨_,equiv,runs⟩ := all_runs env src control bodies
  obtain ⟨op,seen,existsSite,dispatch,bound⟩ := (runs state path).1 pc frame
  cases Option.some.inj (seen.symm.trans read)
  have same := (Control.replay_safe control ((equiv state).mp path)).2.1
  rw [same] at bodies
  have parsed := of_decide_eq_true bodies
  unfold SiteWire.instruction at read
  rw [parsed, Option.bind_some] at read
  unfold SiteWire.lookup at read
  obtain ⟨m,hm,rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨b,hb,hs⟩ := Option.bind_eq_some_iff.mp rest
  have machine := List.mem_of_find?_eq_some hm
  have block := List.mem_of_find?_eq_some hb
  have slot := List.mem_of_getElem? hs
  have key : Control.slotKey id exit ∈ ServiceAdmission.keys ms := by
    refine List.mem_flatMap.mpr ⟨Control.inventory m,List.mem_map_of_mem machine,?_⟩
    refine List.mem_filterMap.mpr ⟨(38,Control.slotKey id exit),?_,rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨.slot id exit,
      List.mem_flatMap.mpr ⟨b,block,slot⟩,rfl⟩)
  obtain ⟨a,issued,_,_,licensed⟩ := ServiceAdmission.coverage services
  obtain ⟨e,checked,_,completion,act,known⟩ := ServiceAdmission.site services machine block slot
  have left : a.plan = plan := Option.some.inj (issued.1.symm.trans plan_ok)
  have right : e.plan = plan := Option.some.inj (checked.1.symm.trans plan_ok)
  have grant := licensed _ key
  unfold ServiceAdmission.Evidence.kind at grant completion act
  rw [left] at grant
  rw [right] at completion act
  rw [act] at bound known
  exact ⟨grant,completion,known,bound,existsSite,fun site ok => by rw [dispatch site ok,act]⟩

#print axioms provider_at
end Omega.Synchronization.Compiler.RustCursor
