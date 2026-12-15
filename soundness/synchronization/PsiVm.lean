import PsiCursor

namespace Omega.Synchronization.Compiler.Vm
open Hosted Hosted.Link Serial Cursor

-- Projected control of instructions/vm/control.rs. A block vector contains
-- its operations followed by its terminator. Generic dispatch reads the
-- original action at that exact position. The Rust classification of fast
-- local operations, argument slots, claims, suspensions, cleanup and data
-- effects is outside this projection.
structure Edge where
  id : Nat
  target : Nat
  index : Nat

inductive Instr where
  | generic
  | localOp
  | call (index : Nat)
  | jump (edge : Edge)
  | branch (yes no : Edge)
  | ret
  | retUnit

structure Lowered where
  id : Nat
  entry : Nat
  blocks : List (List Instr)

-- Resolve against the immutable original roster. In particular a call
-- never demands the callee's translation, even for mutual recursion.
def resolve (m : Machine) (e : Edge) : Option Nat := do
  let block ← m.blocks[e.index]?
  guard (block.id == e.target)
  pure block.id

def project (code : Code) (m : Machine) (original : Action) : Instr → Option Action
  | .generic => some original
  | .localOp => some .localOp
  | .call i => do
    let callee ← code[i]?
    pure (.call callee.id)
  | .jump e => do
    return .jump e.id (← resolve m e)
  | .branch yes no => do
    return .branch yes.id (← resolve m yes) no.id (← resolve m no)
  | .ret => some .ret
  | .retUnit => some .retUnit

-- Compare every position, including unvisited blocks and both branch arms.
def aligned {α β : Type} (test : α → β → Bool) (xs : List α) (ys : List β) : Bool :=
  decide (xs.length = ys.length) && (List.range xs.length).all fun i =>
    match xs[i]?, ys[i]? with
    | some x, some y => test x y
    | _, _ => false

def checkBlock (code : Code) (m : Machine) (b : Block) (ops : List Instr) : Bool :=
  aligned (fun a op => decide (project code m a op = some a)) b.ops ops

def check (code : Code) (idx : Nat) (fast : Lowered) : Bool :=
  match code[idx]? with
  | none => false
  | some m =>
    decide (m.id = fast.id) && decide (m.entry = fast.entry) &&
    m.blocks.any (·.id == m.entry) && aligned (checkBlock code m) m.blocks fast.blocks

-- The cached machine and physical block indices are supplied anew at each
-- step. Both must address the logical frame being resumed.
structure Site where
  owner : Nat
  block : Nat
  fast : Lowered

def accepted (code : Code) (pc : PC) (site : Site) : Bool :=
  check code site.owner site.fast && decide (site.fast.id = pc.machine) &&
    match code[site.owner]? with
    | none => false
    | some m => match m.blocks[site.block]? with
      | none => false
      | some b => decide (b.id = pc.block)

def fetch (code : Code) (pc : PC) (site : Site) : Option Action := do
  let m ← code[site.owner]?
  let b ← m.blocks[site.block]?
  let ops ← site.fast.blocks[site.block]?
  let a ← b.ops[pc.index]?
  let op ← ops[pc.index]?
  project code m a op

private theorem aligned_at {α β : Type} {test : α → β → Bool} {xs : List α}
    {ys : List β} {x : α} {i : Nat} (ok : aligned test xs ys = true)
    (atIndex : xs[i]? = some x) : ∃ y, ys[i]? = some y ∧ test x y = true := by
  have bound := (List.getElem?_eq_some_iff.mp atIndex).choose
  have result := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 i (List.mem_range.mpr bound)
  rw [atIndex] at result
  cases got : ys[i]? with
  | none => simp [got] at result
  | some y => exact ⟨y, rfl, by simpa [got] using result⟩

private theorem find_index {α : Type} {xs : List α} {x : α} {i : Nat} (key : α → Nat)
    (distinct : (xs.map key).Nodup) (slot : xs[i]? = some x) :
    xs.find? (fun a => key a == key x) = some x := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp slot
  have unique := List.pairwise_iff_getElem.mp (List.pairwise_map.mp distinct)
  apply List.find?_eq_some_iff_getElem.mpr
  refine ⟨by simp, i, bound, rfl, ?_⟩
  intro j lt
  exact by simpa using unique j i (Nat.lt_trans lt bound) bound lt

variable {bodies : List Body} {code : Code} {pc : PC} {site : Site}

theorem fetch_exact (ok : Cursor.admit bodies code = true)
    (checked : accepted code pc site = true) :
    fetch code pc site = Cursor.fetch code pc := by
  unfold accepted check at checked
  cases mo : code[site.owner]? with
  | none => simp [mo] at checked
  | some m =>
    cases bo : m.blocks[site.block]? with
    | none => simp [mo, bo] at checked
    | some b =>
      simp only [mo, bo, Bool.and_eq_true, decide_eq_true_eq] at checked
      obtain ⟨⟨⟨⟨⟨owner, _⟩, _⟩, blocks⟩, frame⟩, block⟩ := checked
      obtain ⟨ops, compiled, matched⟩ := aligned_at blocks bo
      simp only [Cursor.admit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
      have machineFind := find_index Machine.id ok.1.2.2 mo
      have blockFind := find_index Block.id (ok.2 m (List.mem_of_getElem? mo)).1.2 bo
      rw [owner.trans frame] at machineFind
      rw [block] at blockFind
      unfold fetch Cursor.fetch
      simp [mo, bo, compiled, machineFind, blockFind]
      cases pos : b.ops[pc.index]? with
      | none => rfl
      | some a =>
        obtain ⟨op, lowered, agrees⟩ := aligned_at matched pos
        simpa [lowered] using of_decide_eq_true agrees


-- Explicit source-order generic translation. This witnesses availability
-- without silently substituting a generic translation for a rejected one.
def generic (m : Machine) : Lowered :=
  ⟨m.id, m.entry, m.blocks.map fun b => b.ops.map fun _ => .generic⟩

private theorem aligned_map {α β : Type} {test : α → β → Bool} {f : α → β}
    (xs : List α) (point : ∀ a, test a (f a) = true) : aligned test xs (xs.map f) = true := by
  simp only [aligned, List.length_map, decide_true, Bool.true_and, List.all_eq_true]
  intro i bound
  have lt := List.mem_range.mp bound
  simp [List.getElem?_map, List.getElem?_eq_getElem lt, point]

theorem available (ok : Cursor.admit bodies code = true) (live : ready code pc = true) :
    ∃ site, accepted code pc site = true := by
  obtain ⟨a, found⟩ := Option.isSome_iff_exists.mp live
  unfold Cursor.fetch at found
  cases mo : code.find? (·.id == pc.machine) with
  | none => simp [mo] at found
  | some m =>
    cases bo : m.blocks.find? (·.id == pc.block) with
    | none => simp [mo, bo] at found
    | some b =>
      have mem := List.mem_of_find?_eq_some mo
      obtain ⟨i, mi⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨j, bj⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some bo)
      have owner : m.id = pc.machine := by simpa using List.find?_some mo
      have block : b.id = pc.block := by simpa using List.find?_some bo
      simp only [Cursor.admit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
      have entry := (ok.2 m mem).1.1
      have same := find_index Machine.id ok.1.2.2 mi
      have present : m.blocks.any (·.id == m.entry) = true := by
        cases start : m.blocks.find? (·.id == m.entry) with
        | none => simp [ready, Cursor.fetch, enter, same, start] at entry
        | some root =>
          have existsRoot := List.find?_some start
          exact List.any_eq_true.mpr ⟨root, List.mem_of_find?_eq_some start, existsRoot⟩
      refine ⟨⟨i, j, generic m⟩, ?_⟩
      simp [accepted, check, generic, mi, bj, present, owner, block]
      apply aligned_map
      intro source
      exact aligned_map _ (fun _ => by simp [project])

-- A failed validation yields no successor. There is no unchecked dispatch
-- if the translation for a machine is unavailable or stale.
def step (code : Code) (site : Site) (u : Choice) (s : Config) : Option Config :=
  if accepted code s.pc site then
    some (if s.stop.isSome then s else
      match s.mode with
      | .running =>
        if !u.sponsored then { s with mode := .paused } else
        match fetch code s.pc site with
        | none => { s with stop := some .badCode }
        | some op =>
          if u.failed then { s with stop := some .executionError }
          else dispatch code u s op
      | .paused => if u.sponsored then { s with mode := .running } else s
      | .outside => match u.reply with
        | none => s
        | some status => { s with mode := status }
      | .finished | .internal | .reentered => s)
  else none

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
  {c : Mandatory.CertifiedPsi q bs offers catalog table capture live}
  {env : Environment} {s t : Config} {u : Choice}

theorem step_exact (ok : Cursor.admit bodies code = true) :
    step code site u s = some t ↔
      accepted code s.pc site = true ∧ Cursor.step code u s = t := by
  unfold step
  split
  next valid =>
    rw [fetch_exact ok valid]
    simp [valid, Cursor.step]
    rfl
  next rejected => simp [rejected]

inductive Reach (c : Mandatory.CertifiedPsi q bs offers catalog table capture live)
    (env : Environment) (code : Code) : Config → Prop where
  | start : Cursor.admit c.val.bodies code = true → Reach c env code (initial code c.val.entry)
  | next {s t : Config} {site : Site} {u : Choice} :
      Reach c env code s → Permitted env c.val.bodies s u → step code site u s = some t →
      Reach c env code t

theorem run_refines (path : Reach c env code s) : Cursor.Reach c env code s := by
  induction path with
  | start ok => exact .start ok
  | next _ permitted advanced ih =>
    obtain ⟨_, rfl⟩ := (step_exact (Cursor.run_refines ih).1).mp advanced
    exact .next ih permitted

theorem lazy_bound (path : Reach c env code s)
    (checked : accepted code s.pc site = true) (slot : Nat) :
    fetch code s.pc site ≠ some (.unbound slot) := by
  have cursor := run_refines path
  rw [fetch_exact (Cursor.run_refines cursor).1 checked]
  exact Cursor.unbound_unreachable cursor (.head _) slot

theorem run_safe (path : Reach c env code s) :
    capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
      c.val.bodies = bs.map (bind table) ∧
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered :=
  Cursor.run_safe (run_refines path)


-- The checker cannot manufacture safety by removing a possible step.
-- Every canonical run has some accepted realization.
theorem run_iff : Reach c env code s ↔ Cursor.Reach c env code s := by
  refine ⟨run_refines, ?_⟩
  intro path
  induction path with
  | start ok => exact .start ok
  | next path permitted ih =>
    obtain ⟨ok, valid, _⟩ := Cursor.run_refines path
    obtain ⟨site, checked⟩ := available ok valid.1
    exact .next (site := site) ih permitted ((step_exact ok).mpr ⟨checked, rfl⟩)

-- A static retranslation includes every machine in source order, even
-- those never requested from the lazy cache. Check the entire roster once.
def checkAll (code : Code) (manifest : List Lowered) : Bool :=
  decide (manifest.length = code.length) && (List.range code.length).all fun i =>
    match manifest[i]? with
    | none => false
    | some fast => check code i fast

variable {manifest : List Lowered}

theorem manifest_at (ok : checkAll code manifest = true) :
    manifest.length = code.length ∧ ∀ i, i < code.length →
      ∃ fast, manifest[i]? = some fast ∧ check code i fast = true := by
  obtain ⟨size, rows⟩ := (Bool.and_eq_true _ _).mp ok
  refine ⟨of_decide_eq_true size, fun i bound => ?_⟩
  have row := List.all_eq_true.mp rows i (List.mem_range.mpr bound)
  cases got : manifest[i]? with
  | none => simp [got] at row
  | some fast => exact ⟨fast, rfl, by simpa [got] using row⟩

-- Any physical location matching the frame suffices. In particular a
-- correct opcode in a different machine or a different block is insufficient.
theorem manifest_fetch {m : Machine} {b : Block}
    (ok : Cursor.admit bodies code = true) (checked : checkAll code manifest = true)
    (row : manifest[site.owner]? = some site.fast)
    (mo : code[site.owner]? = some m) (bo : m.blocks[site.block]? = some b)
    (owner : m.id = pc.machine) (block : b.id = pc.block) :
    accepted code pc site = true ∧ fetch code pc site = Cursor.fetch code pc := by
  obtain ⟨fast, got, valid⟩ :=
    (manifest_at checked).2 site.owner (List.getElem?_eq_some_iff.mp mo).choose
  have same := Option.some.inj (got.symm.trans row)
  rw [same] at valid
  have identity : m.id = site.fast.id := by
    simp only [check, mo, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.1
  have exactSite : accepted code pc site = true := by
    simp [accepted, valid, mo, bo, identity.symm.trans owner, block]
  exact ⟨exactSite, fetch_exact ok exactSite⟩

-- Select deterministically from the manifest. Neither a new vector nor
-- a fresh choice of indices is available to the caller on resume.
def selectSite (code : Code) (manifest : List Lowered) (pc : PC) : Option Site := do
  let i := code.findIdx (·.id == pc.machine)
  let m ← code[i]?
  let j := m.blocks.findIdx (·.id == pc.block)
  let fast ← manifest[i]?
  let _ ← m.blocks[j]?
  pure ⟨i, j, fast⟩

theorem manifest_available (ok : Cursor.admit bodies code = true)
    (checked : checkAll code manifest = true) (live : ready code pc = true) :
    ∃ site, selectSite code manifest pc = some site ∧
      manifest[site.owner]? = some site.fast ∧ accepted code pc site = true ∧
      fetch code pc site = Cursor.fetch code pc := by
  obtain ⟨a, found⟩ := Option.isSome_iff_exists.mp live
  unfold Cursor.fetch at found
  cases mo : code.find? (·.id == pc.machine) with
  | none => simp [mo] at found
  | some m =>
    cases bo : m.blocks.find? (·.id == pc.block) with
    | none => simp [mo, bo] at found
    | some b =>
      have owner : m.id = pc.machine := by simpa using List.find?_some mo
      have block : b.id = pc.block := by simpa using List.find?_some bo
      rw [List.find?_eq_getElem?_findIdx] at mo bo
      obtain ⟨fast, row, _⟩ := (manifest_at checked).2 _ (List.getElem?_eq_some_iff.mp mo).choose
      let selected : Site :=
        ⟨code.findIdx (·.id == pc.machine), m.blocks.findIdx (·.id == pc.block), fast⟩
      refine ⟨selected, ?_, row, manifest_fetch (site := selected) ok checked row mo bo owner block⟩
      simp [selectSite, mo, row, bo, selected]

inductive ManifestReach (c : Mandatory.CertifiedPsi q bs offers catalog table capture live)
    (env : Environment) (code : Code) (manifest : List Lowered) : Config → Prop where
  | start : Cursor.admit c.val.bodies code = true → checkAll code manifest = true →
      ManifestReach c env code manifest (initial code c.val.entry)
  | next {s t : Config} {site : Site} {u : Choice} :
      ManifestReach c env code manifest s → Permitted env c.val.bodies s u →
      selectSite code manifest s.pc = some site → step code site u s = some t →
      ManifestReach c env code manifest t

-- Fixed translations preserve every permitted run, in both directions.
-- The reverse implication uses this same manifest, never the generic witness.
theorem manifest_iff : ManifestReach c env code manifest s ↔
    checkAll code manifest = true ∧ Cursor.Reach c env code s := by
  constructor
  · intro path
    induction path with
    | start ok checked => exact ⟨checked, .start ok⟩
    | next _ permitted _ advanced ih =>
      obtain ⟨_, rfl⟩ := (step_exact (Cursor.run_refines ih.2).1).mp advanced
      exact ⟨ih.1, .next ih.2 permitted⟩
  · rintro ⟨checked, path⟩
    induction path with
    | start ok => exact .start ok checked
    | next path permitted ih =>
      obtain ⟨ok, valid, _⟩ := Cursor.run_refines path
      obtain ⟨site, selected, _, approved, _⟩ := manifest_available ok checked valid.1
      exact .next ih permitted selected ((step_exact ok).mpr ⟨approved, rfl⟩)

theorem manifest_bound (path : ManifestReach c env code manifest s)
    (selected : selectSite code manifest s.pc = some site) (slot : Nat) :
    fetch code s.pc site ≠ some (.unbound slot) := by
  obtain ⟨checked, cursor⟩ := manifest_iff.mp path
  obtain ⟨ok, valid, _⟩ := Cursor.run_refines cursor
  obtain ⟨actual, picked, _, _, same⟩ := manifest_available ok checked valid.1
  obtain rfl := Option.some.inj (picked.symm.trans selected)
  rw [same]
  exact Cursor.unbound_unreachable cursor (.head _) slot

theorem manifest_safe (path : ManifestReach c env code manifest s) :
    capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
      c.val.bodies = bs.map (bind table) ∧
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered :=
  Cursor.run_safe (manifest_iff.mp path).2

-- A direct indexed call followed by a backward edge and distinct ordered
-- successors. A second machine exists, so a wrong callee can still be in range.
private def sample : Code :=
  [⟨7, 9, [⟨9, [.call 8, .branch 4 9 5 10]⟩, ⟨10, [.retUnit]⟩]⟩,
   ⟨8, 2, [⟨2, [.jump 6 2]⟩]⟩]

private def fast : Lowered :=
  ⟨7, 9, [[.call 1, .branch ⟨4,9,0⟩ ⟨5,10,1⟩], [.retUnit]]⟩

example : check sample 0 fast = true := by decide
example : check sample 1 ⟨8, 2, [[.jump ⟨6,2,0⟩]]⟩ = true := by decide
example : check sample 1 ⟨8, 2, [[.jump ⟨6,2,1⟩]]⟩ = false := by decide
example : check sample 0 { fast with id := 8 } = false := by decide
example : check sample 0 { fast with entry := 10 } = false := by decide
example : check sample 0 { fast with blocks := [[.generic, .generic]] } = false := by decide
example : check sample 0 { fast with blocks := [[.generic], [.retUnit]] } = false := by decide
example : check sample 0 { fast with blocks := [[.generic, .generic], [.ret]] } = false := by decide
example : check sample 0 { fast with blocks := [[.localOp, .generic], [.retUnit]] } = false := by decide
example : check sample 0 { fast with blocks := [[.call 0, .generic], [.retUnit]] } = false := by decide
example : check sample 0 { fast with blocks := [[.call 2, .generic], [.retUnit]] } = false := by decide
example : check sample 0 ⟨7, 9, [[.generic, .branch ⟨5,10,1⟩ ⟨4,9,0⟩], [.generic]]⟩ = false := by decide
example : check sample 0 ⟨7, 9, [[.generic, .branch ⟨4,9,0⟩ ⟨5,10,0⟩], [.generic]]⟩ = false := by decide
example : check sample 0 ⟨7, 9, [[.generic, .branch ⟨4,9,0⟩ ⟨6,10,1⟩], [.generic]]⟩ = false := by decide
example : accepted sample ⟨7, 9, 0⟩ ⟨0, 1, fast⟩ = false := by decide

private def loop : Lowered := ⟨8, 2, [[.jump ⟨6,2,0⟩]]⟩
example : checkAll sample [fast, loop] = true := by decide
example : checkAll sample [fast] = false := by decide
example : checkAll sample [fast, loop, loop] = false := by decide
example : checkAll sample [loop, fast] = false := by decide
example : checkAll sample [fast, fast] = false := by decide
example : checkAll sample [fast, ⟨8, 2, [[.retUnit]]⟩] = false := by decide

#print axioms fetch_exact
#print axioms available
#print axioms step_exact
#print axioms run_refines
#print axioms lazy_bound
#print axioms run_safe
#print axioms run_iff
#print axioms manifest_at
#print axioms manifest_fetch
#print axioms manifest_available
#print axioms manifest_iff
#print axioms manifest_bound
#print axioms manifest_safe

end Omega.Synchronization.Compiler.Vm
