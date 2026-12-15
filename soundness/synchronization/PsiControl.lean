import PsiVm

namespace Omega.Synchronization.Compiler.Control
open Hosted Hosted.Link Serial Cursor

-- An instruction occupies one published row. A may-block declaration
-- occupies the last row of its machine and has no executable PC.
inductive Site where
  | localOp
  | call (target : Nat)
  | jump (edge target : Nat)
  | branch (left yes right no : Nat)
  | cases (arms : List (Nat × Nat))
  | ret | retUnit | abort
  | access (tag : Nat)
  | slot (id : Nat) (exit : Bool)
  deriving DecidableEq

structure BlockData where
  id : Nat
  sites : List Site
  deriving DecidableEq

structure Description where
  id : Nat
  entry : Nat
  declaration : Bool
  blocks : List BlockData
  deriving DecidableEq

def slotKey (id : Nat) (exit : Bool) := 2 * id + if exit then 1 else 0

def Site.row : Site → Row
  | .slot id exit => (38, slotKey id exit)
  | .access tag => (tag, 0)
  | _ => (0,0)

def Site.direct : Site → Option Nat
  | .call t => some t
  | _ => none

def inventory (m : Description) : Body :=
  let sites := m.blocks.flatMap BlockData.sites
  ⟨m.id, sites.filterMap Site.direct,
    sites.map Site.row ++ (if m.declaration then [(121,0)] else []), false⟩

-- Resolve the precise slot from the certified table. No caller or
-- scheduler choice supplies a substitute provider.
def resolvedAction (table : Bindings) (id : Nat) (exit : Bool) : Action :=
  let key := slotKey id exit
  match table.lookup key with
  | none => .opaque
  | some (fact, target) =>
    if !valid key fact target then .opaque
    else if target = 0 then
      if fact = 253 then .unbound id else .row (38,fact)
    else .bound target exit

def action (table : Bindings) : Site → Action
  | .localOp => .localOp
  | .call t => .call t
  | .jump e b => .jump e b
  | .branch a b d e => .branch a b d e
  | .cases arms => .casesOnValue arms
  | .ret => .ret
  | .retUnit => .retUnit
  | .abort => .abort
  | .access t => if [71,72,73,74,75].contains t then .row (t,9) else .opaque
  | .slot id exit => resolvedAction table id exit

def link (table : Bindings) (ms : List Description) : Code :=
  ms.map fun m => ⟨m.id, m.entry, m.blocks.map fun b => ⟨b.id, b.sites.map (action table)⟩⟩

variable {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
  {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
  {c : Mandatory.CertifiedPsi q bs offers catalog table capture live}
  {env : Environment} {s : Config} {ms : List Description} {vm : List Vm.Lowered}

def check (c : Mandatory.CertifiedPsi q bs offers catalog table capture live)
    (ms : List Description) (vm : List Vm.Lowered) : Bool :=
  decide (ms.map inventory = bs) && Cursor.admit c.val.bodies (link table ms) &&
    Vm.checkAll (link table ms) vm

theorem unbound_iff {id : Nat} {exit : Bool} :
    action table (.slot id exit) = .unbound id ↔
      table.lookup (slotKey id exit) = some (253,0) ∧ valid (slotKey id exit) 253 0 = true := by
  constructor
  · intro h
    simp only [action, resolvedAction] at h
    split at h
    · contradiction
    next fact target lookup =>
      split at h
      · contradiction
      next ok =>
        split at h
        · subst target
          split at h
          · subst fact
            exact ⟨lookup, by simpa using ok⟩
          · contradiction
        · contradiction
  · rintro ⟨lookup, ok⟩
    simp [action, resolvedAction, lookup, ok]

theorem provider_exact {id target : Nat} {exit tail : Bool}
    (h : action table (.slot id exit) = .bound target tail) :
    tail = exit ∧ ∃ fact, table.lookup (slotKey id exit) = some (fact,target) ∧
      valid (slotKey id exit) fact target = true ∧ target ≠ 0 := by
  simp only [action, resolvedAction] at h
  split at h
  · contradiction
  next fact t lookup =>
    split at h
    · contradiction
    next ok =>
      split at h
      · split at h <;> contradiction
      next nz =>
        cases h
        exact ⟨rfl, fact, lookup, by simpa using ok, nz⟩

-- The check compares ordered direct calls and all row positions rather
-- than accepting membership in a machine-wide set of effects.
theorem inventory_ok (env : Environment) (ok : check c ms vm = true) :
    ms.map inventory = bs ∧ c.val.bodies = ms.map (bind table ∘ inventory) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨_, _, _, _, _, bound, _⟩ := Mandatory.deadlock_free c.property env
  exact ⟨ok.1.1, by rw [← List.map_map, ok.1.1, bound]⟩

theorem start (ok : check c ms vm = true) :
    Vm.ManifestReach c env (link table ms) vm (initial (link table ms) c.val.entry) := by
  simp only [check, Bool.and_eq_true] at ok
  exact .start ok.1.2 ok.2

-- A guarded call can stop, but its crash predicates carry no
-- alternative PC. A later sponsor quantum cannot resume that crash.
theorem call_outcome {code : Code} {target : Nat} {u : Choice}
    (active : s.stop = none) (running : s.mode = .running) (paid : u.sponsored = true)
    (atCall : Cursor.fetch code s.pc = some (.call target)) :
    (u.failed = false ∧ Cursor.step code u s = Cursor.call code s target) ∨
    (u.failed = true ∧ (Cursor.step code u s).stop = some .executionError ∧
     ∀ reply, Cursor.step code reply (Cursor.step code u s) = Cursor.step code u s) := by
  cases failed : u.failed <;> simp [Cursor.step, active, running, paid, atCall, failed, Cursor.dispatch]

theorem replay_safe (ok : check c ms vm = true)
    (path : Vm.ManifestReach c env (link table ms) vm s) :
    capture = some c.val ∧ q.bytes = c.val.bytes ∧ q.entry = c.val.entry ∧
    ms.map inventory = bs ∧ c.val.bodies = ms.map (bind table ∘ inventory) ∧
    s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨held, bytes, entry, _, rest⟩ := Vm.manifest_safe path
  obtain ⟨same, linked⟩ := inventory_ok env ok
  exact ⟨held, bytes, entry, same, linked, rest⟩

-- A successful image-backed check carries the mandatory certificate,
-- the source inventory equality and the fixed manifest decision together.
def issue (c : Mandatory.CertifiedPsi q bs offers catalog table capture live)
    (ms : List Description) (vm : List Vm.Lowered) :
    Option { proof : Mandatory.CertifiedPsi q bs offers catalog table capture live //
      check proof ms vm = true } :=
  if h : check c ms vm = true then some ⟨c, h⟩ else none

theorem all_runs (env : Environment)
    (ticket : { proof : Mandatory.CertifiedPsi q bs offers catalog table capture live //
      check proof ms vm = true }) :
    let installed := ticket.val
    let code := link table ms
    Mandatory.launch q bs offers catalog table capture live = some installed.val ∧
    Vm.ManifestReach installed env code vm (initial code installed.val.entry) ∧
    (∀ t, Vm.ManifestReach installed env code vm t ↔ Cursor.Reach installed env code t) ∧
    ∀ t, Vm.ManifestReach installed env code vm t →
      t.stop ≠ some .badCode ∧ t.mode ≠ .internal ∧ t.mode ≠ .reentered := by
  have ok := ticket.property
  refine ⟨ticket.val.property, start ok, ?_, ?_⟩
  · have approved := ((Bool.and_eq_true _ _).mp ok).2
    intro t
    rw [Vm.manifest_iff]
    exact ⟨And.right, fun path => ⟨approved, path⟩⟩
  · intro t path
    obtain ⟨_, _, _, _, _, safe⟩ := replay_safe ok path
    exact safe

variable {left right : Bindings} {first second : Option Installation} {active other : Nat → Bool}
  {direct : Mandatory.CertifiedPsi q bs offers catalog left first active}
  {saved : Mandatory.CertifiedPsi q bs offers catalog right second other}

-- Binding records need not occur in the same order. Every slot lookup
-- fixes both the host fact and the machine selected for a guest transfer.
private theorem linked_eq (same : ∀ k, left.lookup k = right.lookup k) :
    link left ms = link right ms := by
  have eq : action left = action right := by
    funext site
    cases site <;> try rfl
    simp only [action, resolvedAction, same]
  simp only [link, eq]

theorem changed_slot_refused {key : Nat} (changed : left.lookup key ≠ right.lookup key)
    (a : Mandatory.CertifiedPsi q bs offers catalog left first active)
    (b : Mandatory.CertifiedPsi q bs offers catalog right second other) :
    matchesInstallation a.val b.val = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact changed ((Hosted.Link.paired (Mandatory.launch_iff.mp a.property).2.2
    (Mandatory.launch_iff.mp b.property).2.2 h).2 key)

private theorem move_cursor {code : Code} {env : Environment} {s : Config}
    (same : direct.val = saved.val) (path : Cursor.Reach direct env code s) :
    Cursor.Reach saved env code s := by
  induction path with
  | start ok =>
    rw [same] at ok ⊢
    exact .start ok
  | next _ permitted ih =>
    rw [same] at permitted
    exact .next ih permitted

-- Both launches use the same independent publication, ordered source
-- control and fixed translation. The receiver still checks both. The
-- first control decision transfers after independent mandatory admission
-- and an exact installation match, even for different live-set witnesses.
theorem paired_runs (env : Environment)
    (ok : check direct ms vm = true)
    (same : matchesInstallation direct.val saved.val = true) :
    check saved ms vm = true ∧
    (∀ key, left.lookup key = right.lookup key) ∧
    link left ms = link right ms ∧
    Vm.ManifestReach saved env (link right ms) vm (initial (link right ms) saved.val.entry) ∧
    (∀ s, Vm.ManifestReach direct env (link left ms) vm s ↔
      Vm.ManifestReach saved env (link right ms) vm s) ∧
    ∀ s, Vm.ManifestReach saved env (link right ms) vm s →
      s.stop ≠ some .badCode ∧ s.mode ≠ .internal ∧ s.mode ≠ .reentered := by
  obtain ⟨installed, slots⟩ := Hosted.Link.paired
    (Mandatory.launch_iff.mp direct.property).2.2
    (Mandatory.launch_iff.mp saved.property).2.2 same
  have code : link left ms = link right ms := linked_eq slots
  have verified : check saved ms vm = true := by
    unfold check at ok ⊢
    rwa [installed, code] at ok
  refine ⟨verified, slots, code, start verified, ?_, ?_⟩
  · intro s
    rw [Vm.manifest_iff, Vm.manifest_iff, code]
    exact and_congr_right fun _ => ⟨move_cursor installed, move_cursor installed.symm⟩
  · exact (all_runs env ⟨saved, verified⟩).2.2.2

#print axioms all_runs
#print axioms unbound_iff
#print axioms provider_exact
#print axioms inventory_ok
#print axioms start
#print axioms call_outcome
#print axioms replay_safe
#print axioms changed_slot_refused
#print axioms paired_runs

end Omega.Synchronization.Compiler.Control
