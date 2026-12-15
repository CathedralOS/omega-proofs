import PsiControl

namespace Omega.Synchronization.Compiler.NeutralExecution
open Hosted Hosted.Link Serial Cursor

-- Positive lists on both sides of linking. In particular, even an access
-- with tag zero or a slot with a known local provider is out of profile.
def siteOK : Control.Site → Bool
  | .localOp | .call _ | .jump .. | .branch .. | .cases _
  | .ret | .retUnit | .abort => true
  | .slot .. | .access _ => false

def allowed : Action → Bool
  | .localOp | .call _ | .jump .. | .branch .. | .casesOnValue _
  | .ret | .retUnit | .abort => true
  | .row _ | .opaque | .bound .. | .unbound _ => false

def check (ms : List Control.Description) : Bool :=
  ms.all fun m => !m.declaration && m.blocks.all fun b => b.sites.all siteOK

variable {ms : List Control.Description} {table : Bindings}

-- Coverage includes dormant machines and all blocks, even those with
-- no predecessor. Entry existence and well-formedness come from Control.
theorem check_iff : check ms = true ↔
    ∀ m ∈ ms, m.declaration = false ∧
      ∀ b ∈ m.blocks, ∀ site ∈ b.sites, siteOK site = true := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true']

theorem covered {pc : PC} {a : Action} (clean : check ms = true)
    (found : Cursor.fetch (Control.link table ms) pc = some a) : allowed a = true := by
  simp only [Cursor.fetch, Bind.bind, Option.bind_eq_some_iff] at found
  obtain ⟨_, machine, _, block, site⟩ := found
  obtain ⟨m, owner, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some machine)
  obtain ⟨b, body, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some block)
  obtain ⟨op, mem, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? site)
  have inside := (check_iff.mp clean m owner).2 b body op mem
  cases op <;> first | rfl | contradiction

private theorem dispatch_mode {code : Code} {u : Choice} {s : Config} {a : Action}
    (ok : allowed a = true) : (Cursor.dispatch code u s a).mode = s.mode := by
  cases a <;> first | rfl | contradiction | skip
  case casesOnValue => simp only [Cursor.dispatch]; split <;> rfl
  all_goals simp only [Cursor.dispatch, leave]; split <;> rfl

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {capture : Option Installation} {live : Nat → Bool}
  {c : Mandatory.CertifiedPsi q bs offers catalog table capture live}
  {vm : List Vm.Lowered} {env : Environment} {s : Config}

private theorem modes (clean : check ms = true) (path : Cursor.Reach c env (Control.link table ms) s) :
    s.mode = .running ∨ s.mode = .paused := by
  induction path with
  | start _ => exact .inl rfl
  | @next prev u _ _ ih =>
    unfold Cursor.step
    split
    · exact ih
    rcases ih with running | paused
    · simp only [running]
      split
      · exact .inr rfl
      split
      · exact .inl rfl
      next a found =>
        split
        · exact .inl rfl
        · exact .inl ((dispatch_mode (covered clean found)).trans running)
    · simp only [paused]
      split
      · exact .inl rfl
      · exact .inr paused

-- The selected VM translation and canonical instruction coincide at every
-- live continuation. No reachability or sponsor choice is used by check.
theorem invariant (control : Control.check c ms vm = true) (clean : check ms = true)
    (path : Vm.ManifestReach c env (Control.link table ms) vm s) :
    (s.mode = .running ∨ s.mode = .paused) ∧ s.stop ≠ some .badCode ∧
    ∀ pc ∈ s.pc :: s.saved, ∃ a site, allowed a = true ∧
      Cursor.fetch (Control.link table ms) pc = some a ∧
      Vm.selectSite (Control.link table ms) vm pc = some site ∧
      Vm.accepted (Control.link table ms) pc site = true ∧
      Vm.fetch (Control.link table ms) pc site = some a := by
  have cursor := (Vm.manifest_iff.mp path).2
  obtain ⟨admitted, valid, _⟩ := Cursor.run_refines cursor
  have checked := (Bool.and_eq_true _ _ |>.mp control).2
  refine ⟨modes clean cursor, valid.2.2, ?_⟩
  intro pc mem
  have ready : Cursor.ready (Control.link table ms) pc = true := by
    rcases List.mem_cons.mp mem with rfl | saved
    · exact valid.1
    · exact valid.2.1 _ saved
  obtain ⟨a, found⟩ := Option.isSome_iff_exists.mp ready
  obtain ⟨site, pick, _, ok, same⟩ := Vm.manifest_available admitted checked ready
  exact ⟨a, site, covered clean found, found, pick, ok, same.trans found⟩

private def sample (declaration : Bool) (op : Control.Site) : List Control.Description :=
  [⟨1, 1, false, [⟨1, [.localOp, .call 1, .retUnit]⟩]⟩,
   ⟨2, 1, declaration, [⟨1, [.ret]⟩, ⟨2, [op, .abort]⟩]⟩]

#guard check (sample false .localOp)
#guard !check (sample true .localOp)
#guard !check (sample false (.slot 1 true))
#guard !check (sample false (.slot 2 false))
#guard !check (sample false (.access 0))
#guard !check (sample false (.access 71))
#guard [Action.row (0,0), .opaque, .unbound 1, .bound 1 false, .bound 1 true].all (!allowed ·)

#print axioms check_iff
#print axioms covered
#print axioms invariant

end Omega.Synchronization.Compiler.NeutralExecution
