import PsiHostedExecution

namespace Omega.Synchronization.Compiler.Hosted.Link
open Serial

-- A publication supplies direct edges and a slot at each boundary site.
-- A slot encodes 2 * boundary ID + completion bit. A local resolution
-- names its callee. A host resolution has no guest edge.
abbrev Bindings := List (Nat × (Nat × Nat))

def valid (slot fact target : Nat) : Bool :=
  decide (slot ≥ 2) &&
  if slot % 2 = 0 then
    if fact = 2 then target != 0 else [4,6,8,11,12,13,253].contains fact && target == 0
  else
    if fact = 3 then target != 0 else fact == 5 && target == 0

def origin (table : Bindings) (r : Row) : Nat :=
  match r.1 with
  | 0 => 0
  | 121 => 1
  | 127 => 14
  | 111 => 10
  | 71 | 72 | 73 | 74 | 75 => 9
  | 38 => (table.lookup r.2).getD (255,0) |>.1
  | _ => 255

def edge (table : Bindings) (r : Row) : Option Nat := do
  guard (r.1 == 38)
  let (_, target) ← table.lookup r.2
  guard (target != 0)
  return target

def bind (table : Bindings) (b : Body) : Body :=
  { b with calls := b.calls ++ b.rows.filterMap (edge table)
           rows := b.rows.map fun r => (r.1, origin table r) }

def sites (bs : List Body) : List Nat :=
  bs.flatMap fun b => b.rows.filterMap fun r => if r.1 == 38 then some r.2 else none

def resolved (table : Bindings) (bs : List Body) : Bool :=
  decide (table.map Prod.fst).Nodup &&
  table.all (fun (slot, fact, target) =>
    valid slot fact target && (sites bs).contains slot) &&
  (sites bs).all fun k => (table.lookup k).isSome

def linked (bs : List Body) (table : Bindings) (p : Installation) : Bool :=
  resolved table bs && decide (p.bodies = bs.map (bind table))

-- This is also used for exact replay. The installer supplies the actual
-- bindings and the receiver supplies the expected bytes and selected root.
def admit (q : Request) (bs : List Body) (table : Bindings) (p : Installation)
    (live : Nat → Bool) : Bool :=
  linked bs table p && (install reviewed q p live).isSome

variable {bs : List Body} {table : Bindings} {p : Installation} {q : Request}
  {live : Nat → Bool}

private theorem found_mem {k : Nat} {v : Nat × Nat} (h : table.lookup k = some v) :
    (k,v) ∈ table := by
  induction table with
  | nil => contradiction
  | cons e tail ih =>
    rcases e with ⟨id, a⟩
    by_cases eq : id = k
    · subst id
      simp [List.lookup] at h
      simp [h]
    · have ne : (k == id) = false := by simp [Ne.symm eq]
      exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup, ne] using h))

theorem exact_link (ok : admit q bs table p live = true) :
    q.bytes = p.bytes ∧ q.entry = p.entry ∧ p.bodies = bs.map (bind table) ∧
    ∀ k ∈ sites bs, ∃ answer, table.lookup k = some answer ∧ valid k answer.1 answer.2 = true := by
  simp only [admit, linked, resolved, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨_, entries⟩, found⟩, bodies⟩, v, started⟩ := ok
  have path : Execution reviewed q p live (⟨fun _ => False, by simp⟩) [p.entry] .running :=
    .start started
  obtain ⟨bytes, root, _⟩ := execution_admitted path
  refine ⟨bytes, root, bodies, ?_⟩
  intro k hk
  obtain ⟨answer, same⟩ := found k hk
  exact ⟨answer, same, (entries (k, answer) (found_mem same)).1⟩

theorem edges (ok : admit q bs table p live = true) {b : Body} (mem : b ∈ bs) :
    bind table b ∈ p.bodies ∧
    (∀ id ∈ b.calls, id ∈ (bind table b).calls) ∧
    ∀ k fact target, (38,k) ∈ b.rows → table.lookup k = some (fact,target) →
      target ≠ 0 → target ∈ (bind table b).calls := by
  rw [(exact_link ok).2.2.1]
  refine ⟨List.mem_map_of_mem mem, fun _ h => List.mem_append_left _ h, ?_⟩
  intro k fact target row same nz
  exact List.mem_append_right _ (List.mem_filterMap.mpr
    ⟨(38,k), row, by simp [edge, same, nz, guard]⟩)

-- Every occurrence is resolved through the same table. In particular a
-- second site cannot change the target or the origin of a repeated slot.
theorem site (ok : admit q bs table p live = true) {b : Body} (mem : b ∈ bs)
    {k : Nat} (row : (38,k) ∈ b.rows) :
    ∃ fact target, table.lookup k = some (fact,target) ∧ valid k fact target = true ∧
      (38,fact) ∈ (bind table b).rows ∧ (target ≠ 0 → target ∈ (bind table b).calls) := by
  have used : k ∈ sites bs := List.mem_flatMap.mpr
    ⟨b, mem, List.mem_filterMap.mpr ⟨(38,k), row, rfl⟩⟩
  obtain ⟨⟨fact,target⟩, same, allowed⟩ := (exact_link ok).2.2.2 k used
  refine ⟨fact,target,same,allowed,?_,(edges ok mem).2.2 k fact target row same⟩
  exact List.mem_map.mpr ⟨(38,k), row, by simp [origin, same]⟩

theorem automatic {summary} (shape : closed p live)
    (absence : Compatibility.check summary (projection p) = true)
    (facts : ∀ b ∈ p.bodies, ∀ r ∈ b.rows, r.2 = 0) :
    admit ⟨p.bytes, p.entry⟩ p.bodies [] p live = true := by
  have zero : ∀ b ∈ p.bodies, ∀ r ∈ b.rows, r = (0,0) := by
    intro b hb r hr
    have mem : r.1 ∈ projection p :=
      List.mem_map_of_mem (show r ∈ p.bodies.flatMap Body.rows from List.mem_flatMap.mpr ⟨b,hb,hr⟩)
    exact Prod.ext ((Compatibility.absence_iff.mp absence).2.2 _ mem) (facts b hb r hr)
  have noSites : sites p.bodies = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    obtain ⟨b,hb,rows⟩ := List.mem_flatMap.mp hk
    obtain ⟨r,hr,h⟩ := List.mem_filterMap.mp rows
    rw [zero b hb r hr] at h
    contradiction
  have same : p.bodies.map (bind []) = p.bodies := by
    apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
    intro b hb
    have empty : b.rows.filterMap (edge []) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      obtain ⟨r,hr,h⟩ := List.mem_filterMap.mp hk
      rw [zero b hb r hr] at h
      contradiction
    have unchanged : b.rows.map (fun r => (r.1, origin [] r)) = b.rows := by
      apply List.map_congr_left (g := id) _ |>.trans (List.map_id _)
      intro r hr
      rw [zero b hb r hr]
      rfl
    simp only [bind, empty, unchanged, List.append_nil, id_eq]
  simp [admit, linked, resolved, noSites, same, install, neutral_auto policy_reviewed shape absence facts]

theorem safe (ok : admit q bs table p live = true) (env : Environment) :
    Execution reviewed q p live env [p.entry] .running ∧
    ∀ stack s, Execution reviewed q p live env stack s → s ≠ .internal ∧ s ≠ .reentered := by
  obtain ⟨_, started⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨v, launch⟩ := Option.isSome_iff_exists.mp started
  exact ⟨.start launch, fun _ _ path => (hosted_deadlock_free policy_reviewed path).2.2⟩

-- The independent publication supplies the local provider candidates.
-- A host adapter cannot invent a guest transfer. A local transfer must
-- belong to the right boundary even when a substituted edge would also
-- lead to a closed, internally safe body.
abbrev Offers := List (Nat × Nat)

def supported (offers : Offers) (bindings : Bindings) : Bool :=
  bindings.all fun (key, _, target) =>
    target == 0 || offers.contains (key / 2, target)

def certified (q : Request) (bs : List Body) (offers : Offers)
    (table : Bindings) (p : Installation) (live : Nat → Bool) : Bool :=
  supported offers table && admit q bs table p live

variable {offers : Offers}

theorem selected (ok : certified q bs offers table p live = true)
    {b : Body} (mem : b ∈ bs) {k : Nat} (row : (38,k) ∈ b.rows) :
    ∃ fact target, table.lookup k = some (fact,target) ∧
      (38,fact) ∈ (bind table b).rows ∧
      (target ≠ 0 → (k / 2, target) ∈ offers ∧ target ∈ (bind table b).calls) := by
  obtain ⟨choices, admitted⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨fact,target,hit,_,occurs,edge⟩ := site admitted mem row
  refine ⟨fact,target,hit,occurs, fun nz => ⟨?_,edge nz⟩⟩
  have offered := List.all_eq_true.mp choices (k,fact,target) (found_mem hit)
  simpa [nz] using offered

theorem unoffered {k target fact : Nat} (hit : table.lookup k = some (fact,target))
    (nz : target ≠ 0) (absent : (k / 2, target) ∉ offers) :
    certified q bs offers table p live = false := by
  have no : supported offers table = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have h := List.all_eq_true.mp yes (k,fact,target) (found_mem hit)
    simp [nz, absent] at h
  simp [certified, no]

theorem neutral {summary} (shape : closed p live)
    (absence : Compatibility.check summary (projection p) = true)
    (facts : ∀ b ∈ p.bodies, ∀ r ∈ b.rows, r.2 = 0) :
    certified ⟨p.bytes, p.entry⟩ p.bodies offers [] p live = true := by
  simp [certified, supported, automatic shape absence facts]

theorem certified_safe (ok : certified q bs offers table p live = true) (env : Environment) :
    q.bytes = p.bytes ∧ q.entry = p.entry ∧ p.bodies = bs.map (bind table) ∧
    Execution reviewed q p live env [p.entry] .running ∧
    ∀ stack s, Execution reviewed q p live env stack s → s ≠ .internal ∧ s ≠ .reentered := by
  have accepted := (Bool.and_eq_true _ _ |>.mp ok).2
  obtain ⟨bytes, root, exactBodies, _⟩ := exact_link accepted
  exact ⟨bytes, root, exactBodies, safe accepted env⟩

#print axioms selected
#print axioms unoffered
#print axioms neutral
#print axioms certified_safe
#print axioms exact_link
#print axioms edges
#print axioms site
#print axioms automatic
#print axioms safe
end Omega.Synchronization.Compiler.Hosted.Link
