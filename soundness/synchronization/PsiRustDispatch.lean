import PsiRustCursor
import PsiSiteExecution

namespace Omega.Synchronization.Compiler.RustCursor
open Hosted Hosted.Link Serial Mandatory

variable {source : ByteArray}

-- The Rust vectors omit the terminator. It has its own field in both
-- the source and the compiled block. Rebuild that layout from the
-- flattened control inventory and index both vectors with one result.
def select {α : Type} (p : Position) (sites : List α) : Option α :=
  match p with
  | .operation index => sites.dropLast[index]?
  | .terminator => sites.getLast?
  | .invalid => none

theorem split_fetch {α : Type} (ok : check source = true) (sites : List α)
    (m b i : Nat) :
    (run source m b i m b sites.dropLast.length).bind (fun p => select p sites) =
      sites[i]? := by
  rw [exact ok, Option.bind_some]
  by_cases empty : sites = []
  · subst sites
    cases position m b i m b ([] : List α).dropLast.length <;> simp [select]
  have apart := List.dropLast_concat_getLast empty
  have view := congrArg (fun l => l[i]?) apart
  change (sites.dropLast ++ [sites.getLast empty])[i]? = sites[i]? at view
  rcases Nat.lt_trichotomy i sites.dropLast.length with lt | eq | gt
  · rw [operation lt, ← view, List.getElem?_append_left lt]
    rfl
  · subst i
    rw [terminator, ← view, List.getElem?_append_right (Nat.le_refl _)]
    simp [select, List.getLast?_eq_some_getLast empty]
  · rw [invalid (.inr (.inr gt)), List.getElem?_eq_none]
    · rfl
    · have len := congrArg List.length apart
      simp only [List.length_append, List.length_singleton] at len
      omega

-- An ordinary call saves the continuation before the callee starts.
-- A successful operation fetch bounds that increment by the vector length.
theorem next_position (ok : check source = true) {m b i n : Nat}
    (site : run source m b i m b n = some (.operation i)) :
    i + 1 ≤ n ∧
      ((i + 1 < n ∧ run source m b (i + 1) m b n = some (.operation (i + 1))) ∨
       (i + 1 = n ∧ run source m b (i + 1) m b n = some .terminator)) := by
  rw [exact ok] at site
  have lt : i < n := by
    rcases Nat.lt_trichotomy i n with h | h | h
    · exact h
    · subst i
      simp [terminator] at site
    · rw [invalid (.inr (.inr h))] at site
      cases site
  refine ⟨lt, ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt) with h | h
  · exact .inl ⟨h, by rw [exact ok, operation h]⟩
  · change i + 1 = n at h
    exact .inr ⟨h, by rw [exact ok, h, terminator]⟩

-- Resolve both physical indices before consulting the cursor. The
-- translation and the original must have equal lengths. Both selections
-- use the single result of the decoded source function.
def fetch (src : ByteArray) (code : Cursor.Code) (pc : Cursor.PC) (site : Vm.Site) :
    Option Cursor.Action := do
  let m ← code[site.owner]?
  let b ← m.blocks[site.block]?
  let fast ← site.fast.blocks[site.block]?
  guard (fast.length = b.ops.length)
  let pos ← run src pc.machine pc.block pc.index m.id b.id b.ops.dropLast.length
  let a ← select pos b.ops
  let op ← select pos fast
  Vm.project code m a op

variable {code : Cursor.Code} {pc : Cursor.PC} {site : Vm.Site}

theorem fetch_exact (ok : check source = true) (valid : Vm.accepted code pc site = true) :
    fetch source code pc site = Vm.fetch code pc site := by
  unfold Vm.accepted Vm.check at valid
  cases mo : code[site.owner]? with
  | none => simp [mo] at valid
  | some m =>
    cases bo : m.blocks[site.block]? with
    | none => simp [mo, bo] at valid
    | some b =>
      simp only [mo, bo, Bool.and_eq_true, decide_eq_true_eq] at valid
      obtain ⟨⟨⟨⟨⟨owner, _⟩, _⟩, blocks⟩, frame⟩, block⟩ := valid
      obtain ⟨fast, compiled, matched⟩ := Vm.aligned_at blocks bo
      have length : fast.length = b.ops.length :=
        (of_decide_eq_true ((Bool.and_eq_true _ _).mp matched).1).symm
      have original := split_fetch ok b.ops pc.machine pc.block pc.index
      have lowered := split_fetch ok fast pc.machine pc.block pc.index
      have sizes : fast.dropLast.length = b.ops.dropLast.length := by simp [length]
      rw [sizes] at lowered
      cases pos : run source pc.machine pc.block pc.index pc.machine pc.block b.ops.dropLast.length with
      | none => rw [exact ok] at pos; contradiction
      | some p =>
        rw [pos, Option.bind_some] at original lowered
        simp only [List.length_dropLast] at pos
        simp [fetch, Vm.fetch, guard, mo, bo, compiled, length, owner.trans frame, block, pos,
          original, lowered]

-- Model charging only after both fetches succeed. Rejected translations
-- and invalid positions cannot take a step or masquerade as returns.
def step (src : ByteArray) (code : Cursor.Code) (site : Vm.Site)
    (u : Cursor.Choice) (s : Cursor.Config) : Option Cursor.Config := do
  guard (Vm.accepted code s.pc site)
  let op ← fetch src code s.pc site
  if s.stop.isSome then return s
  match s.mode with
  | .running =>
    if !u.sponsored then return {s with mode := .paused}
    if u.failed then return {s with stop := some .executionError}
    return Cursor.dispatch code u s op
  | .paused => return if u.sponsored then {s with mode := .running} else s
  | .outside => return match u.reply with
    | none => s
    | some status => {s with mode := status}
  | .finished | .internal | .reentered => return s

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {env : Environment} {s t : Cursor.Config} {u : Cursor.Choice}

theorem step_exact (ok : check source = true) (path : Vm.Reach c env code s)
    (site : Vm.Site) (u : Cursor.Choice) :
    step source code site u s = Vm.step code site u s := by
  obtain ⟨admit, ready, _⟩ := Cursor.run_refines (Vm.run_refines path)
  by_cases choice : Vm.accepted code s.pc site = true
  · obtain ⟨op,found⟩ := Option.isSome_iff_exists.mp ready.1
    simp [step, Vm.step, guard, choice, fetch_exact ok choice, Vm.fetch_exact admit choice, found]
    split
    · rfl
    · cases s.mode <;> cases u.sponsored <;> cases u.failed <;> rfl
  · simp [step, Vm.step, guard, choice]

inductive Reach (src : ByteArray) (cert : CertifiedPsi q bs offers catalog table capture live)
    (env : Environment) (code : Cursor.Code) : Cursor.Config → Prop where
  | start : Cursor.admit cert.val.bodies code = true →
      Reach src cert env code (Cursor.initial code cert.val.entry)
  | next {s t : Cursor.Config} {site : Vm.Site} {u : Cursor.Choice} :
      Reach src cert env code s → Cursor.Permitted env cert.val.bodies s u →
      step src code site u s = some t → Reach src cert env code t

theorem reach_iff (ok : check source = true) :
    Reach source c env code s ↔ Vm.Reach c env code s := by
  constructor
  · intro path
    induction path with
    | start admit => exact .start admit
    | next _ allowed advanced ih =>
      rw [step_exact ok ih] at advanced
      exact .next ih allowed advanced
  · intro path
    induction path with
    | start admit => exact .start admit
    | next prev allowed advanced ih =>
      rw [← step_exact ok prev] at advanced
      exact .next ih allowed advanced

-- A checked image has an initial state. A choice of validated cache
-- contents may change on every step. Every saved return position is
-- governed by the same selector as the current instruction.
theorem all_runs {kind : CallGraph.Profile} {ms : List Control.Description}
    {vm : List Vm.Lowered} (environment : Environment)
    (src : check source = true)
    (issued : Control.check c ms vm = true)
    (bodies : SiteWire.check kind q.bytes ms = true) :
    let linked := Control.link table ms
    Reach source c environment linked (Cursor.initial linked c.val.entry) ∧
    (∀ state, Reach source c environment linked state ↔
      Vm.ManifestReach c environment linked vm state) ∧
    ∀ state, Reach source c environment linked state →
      (∀ pos ∈ state.pc :: state.saved, ∃ op,
        SiteWire.instruction kind c.val.bytes pos = some op ∧
        (∃ slot, Vm.accepted linked pos slot = true) ∧
        (∀ slot, Vm.accepted linked pos slot = true →
          fetch source linked pos slot = some (Control.action table op)) ∧
        (∀ key, Control.action table op ≠ .unbound key)) ∧
      (∀ slot choice after, step source linked slot choice state = some after ↔
        Vm.accepted linked state.pc slot = true ∧ Cursor.step linked choice state = after) ∧
      state.stop ≠ some .badCode ∧ state.mode ≠ .internal ∧ state.mode ≠ .reentered := by
  obtain ⟨start, same, safe⟩ := SiteWire.lazy_runs environment issued bodies
  refine ⟨(reach_iff src).mpr start, fun st => (reach_iff src).trans (same st), ?_⟩
  intro state path
  have runVM := (reach_iff src).mp path
  obtain ⟨frames, choices, result⟩ := safe state runVM
  refine ⟨?_, ?_, result⟩
  · intro pos mem
    obtain ⟨op, read, existsSlot, actions, bound⟩ := frames pos mem
    exact ⟨op, read, existsSlot,
      fun slot valid => (fetch_exact src valid).trans (actions slot valid), bound⟩
  · intro slot choice after
    rw [step_exact src runVM]
    exact choices slot choice after

#print axioms split_fetch
#print axioms next_position
#print axioms fetch_exact
#print axioms step_exact
#print axioms reach_iff
#print axioms all_runs

end Omega.Synchronization.Compiler.RustCursor
