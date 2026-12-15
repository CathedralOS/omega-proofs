import PsiHostedGate

namespace Omega.Synchronization.Compiler.Hosted.Link
open Serial

-- Equality of filtered edge lists alone loses the positions of host
-- adapters. The installed origin at each row determines those positions.
private theorem aligned {xs : List Row} {f g : Row → Option Nat}
    (shape : ∀ r ∈ xs, (f r).isSome = (g r).isSome)
    (same : xs.filterMap f = xs.filterMap g) : ∀ r ∈ xs, f r = g r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := shape x (by simp)
    have tail := ih (fun r mem => shape r (List.mem_cons_of_mem _ mem))
    cases h : f x <;> cases k : g x <;> simp [h, k] at head same
    · intro r hit
      rcases List.mem_cons.mp hit with rfl | mem
      · exact h.trans k.symm
      · exact tail same r mem
    · intro r hit
      rcases List.mem_cons.mp hit with rfl | mem
      · exact h.trans ((congrArg some same.1).trans k.symm)
      · exact tail same.2 r mem

private theorem local_iff {slot fact id : Nat} (ok : valid slot fact id = true) :
    id ≠ 0 ↔ fact = 2 ∨ fact = 3 := by
  unfold valid at ok
  repeat' split at ok
  all_goals simp_all <;> grind

variable {q : Request} {bs : List Body} {left right : Bindings} {p : Installation}
  {active other : Nat → Bool}

private theorem unused {table : Bindings} {k : Nat} (ok : admit q bs table p active = true)
    (absent : k ∉ sites bs) : table.lookup k = none := by
  have resolvedAll := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).1
  have used := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp resolvedAll).1).2
  apply List.lookup_eq_none_iff.mpr
  rintro ⟨id, fact, target⟩ mem
  have contains := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp used _ mem)).2
  exact bne_iff_ne.mpr fun eq => absent (eq.symm ▸ List.contains_iff_mem.mp contains)

-- Same publication and installed graph, possibly different proposed live
-- sets. Recover the resolution of every slot, including dormant sites.
theorem unique_provider (a : admit q bs left p active = true)
    (b : admit q bs right p other = true) (k : Nat) :
    left.lookup k = right.lookup k := by
  by_cases used : k ∈ sites bs
  case neg => rw [unused a used, unused b used]
  obtain ⟨body, mem, occurrence⟩ := List.mem_flatMap.mp used
  obtain ⟨⟨tag, slot⟩, row, keep⟩ := List.mem_filterMap.mp occurrence
  simp only at keep
  by_cases ht : tag = 38 <;> simp [ht] at keep
  subst tag slot
  have exactBody := List.map_inj_left.mp
    ((exact_link a).2.2.1.symm.trans (exact_link b).2.2.1) body mem
  have rows := List.map_inj_left.mp (congrArg Body.rows exactBody)
  have calls := List.append_cancel_left (congrArg Body.calls exactBody)
  have facts : ∀ j, (38,j) ∈ body.rows →
      ∃ fact x y, left.lookup j = some (fact,x) ∧ right.lookup j = some (fact,y) ∧
        (x ≠ 0 ↔ y ≠ 0) := by
    intro j siteRow
    obtain ⟨l,x,lhs,vl,_⟩ := site a mem siteRow
    obtain ⟨r,y,rhs,vr,_⟩ := site b mem siteRow
    have e := congrArg Prod.snd (rows (38,j) siteRow)
    have eq : l = r := by simpa [origin, lhs, rhs] using e
    subst r
    exact ⟨l,x,y,lhs,rhs,(local_iff vl).trans (local_iff vr).symm⟩
  have shape : ∀ r ∈ body.rows, (edge left r).isSome = (edge right r).isSome := by
    rintro ⟨t, j⟩ present
    by_cases boundary : t = 38
    · subst t
      obtain ⟨f,x,y,lhs,rhs,nz⟩ := facts j present
      by_cases h : x ≠ 0
      · simp [edge, guard, lhs, rhs, h, nz.mp h]
      · simp [edge, guard, lhs, rhs, Decidable.not_not.mp h, Decidable.not_not.mp (mt nz.mpr h)] <;> rfl
    · simp [edge, guard, boundary] <;> rfl
  have target := aligned shape calls (38,k) row
  obtain ⟨f,x,y,lhs,rhs,nz⟩ := facts k row
  rw [lhs, rhs]
  by_cases h : x ≠ 0
  · simpa [edge, guard, lhs, rhs, h, nz.mp h] using target
  · have hy := mt nz.mpr h
    simp_all

theorem replay_unique {catalog offers} (a : Gate.replay q bs offers catalog left p active = true)
    (b : Gate.replay q bs offers catalog right p other = true) (k : Nat) :
    left.lookup k = right.lookup k := by
  simp only [Gate.replay, certified, Bool.and_eq_true] at a b
  exact unique_provider a.2.2 b.2.2 k

-- A strict launch needs no dispatch file, observed events or external
-- certificate premise. For compatibility launches the same conclusion
-- requires the reported branch, which is decided before guest execution.
theorem launch_safe {catalog offers strict forced captured}
    (runs : Gate.prepareHosted strict forced captured q bs offers catalog left p active ≠ .refused)
    (claim : (strict || forced) = true ∨
      Gate.prepareHosted strict forced captured q bs offers catalog left p active = .reported)
    (env : Environment) :
    q.bytes = p.bytes ∧ q.entry = p.entry ∧ catalog = p.descriptors ∧
    p.bodies = bs.map (bind left) ∧
    (∀ alt live, Gate.replay q bs offers catalog alt p live = true →
      ∀ k, left.lookup k = alt.lookup k) ∧
    Execution reviewed q p active env [p.entry] .running ∧
    ∀ stack s, Execution reviewed q p active env stack s → s ≠ .internal ∧ s ≠ .reentered := by
  have issued := claim.elim (fun h => Gate.mandatory h runs) id
  obtain ⟨_, same, cert⟩ := Gate.reported_iff.mp issued
  have ok : Gate.replay q bs offers catalog left p active = true := by
    simp [Gate.replay, same, cert]
  obtain ⟨bytes, entry, descriptors, bodies, safe⟩ := Gate.replay_safe ok env
  exact ⟨bytes, entry, descriptors, bodies, fun _ _ valid => replay_unique ok valid, safe⟩

-- A second launch can be valid on its own while choosing another
-- authorized provider. Pairing requires identity with the first launch.
def matchesInstallation (a b : Installation) : Bool :=
  decide (a.bytes = b.bytes ∧ a.entry = b.entry ∧ a.descriptors = b.descriptors ∧
    a.bodies = b.bodies)

theorem paired {catalog offers} {second : Installation}
    (a : Gate.replay q bs offers catalog left p active = true)
    (b : Gate.replay q bs offers catalog right second other = true)
    (same : matchesInstallation p second = true) :
    p = second ∧ ∀ k, left.lookup k = right.lookup k := by
  have eq : p = second := by
    cases p
    cases second
    simp only [matchesInstallation, decide_eq_true_eq] at same
    obtain ⟨rfl,rfl,rfl,rfl⟩ := same
    rfl
  subst second
  exact ⟨rfl, replay_unique a b⟩

private theorem move_path {env stack state}
    (start : Execution reviewed q p other env [p.entry] .running)
    (path : Execution reviewed q p active env stack state) :
    Execution reviewed q p other env stack state := by
  induction path with
  | start => exact start
  | call _ body edge ih => exact .call ih body edge
  | indirect _ body site member allowed ih => exact .indirect ih body site member allowed
  | transfer _ body edge ih => exact .transfer ih body edge
  | leave _ ih => exact .leave ih
  | row _ body occurrence result ih => exact .row ih body occurrence result
  | pause _ ih => exact .pause ih
  | resume _ ih => exact .resume ih
  | poll _ reply ih => exact .poll ih reply

-- Under the same environment contract, paired launches have exactly
-- the same reachable stacks and states, even after arbitrary resumes.
theorem paired_execution {catalog offers} {second : Installation}
    (a : Gate.replay q bs offers catalog left p active = true)
    (b : Gate.replay q bs offers catalog right second other = true)
    (same : matchesInstallation p second = true) (env : Environment) (stack state) :
    Execution reviewed q p active env stack state ↔
      Execution reviewed q second other env stack state := by
  obtain ⟨rfl, _⟩ := paired a b same
  exact ⟨move_path (Gate.replay_safe b env).2.2.2.2.1,
         move_path (Gate.replay_safe a env).2.2.2.2.1⟩

-- A complete capture of a closed, neutral installation cannot take
-- the unreported path, even for ordinary invocations.
theorem neutral_reported {summary} (shape : closed p active)
    (absence : Compatibility.check summary (projection p) = true)
    (facts : ∀ b ∈ p.bodies, ∀ r ∈ b.rows, r.2 = 0) (strict forced : Bool) (offers : Offers) :
    Gate.prepareHosted strict forced true ⟨p.bytes,p.entry⟩ p.bodies offers p.descriptors []
      p active = .reported :=
  Gate.reported_iff.mpr ⟨rfl, rfl, neutral shape absence facts⟩

#print axioms neutral_reported
#print axioms paired_execution
#print axioms paired
#print axioms launch_safe
#print axioms unique_provider
#print axioms replay_unique
end Omega.Synchronization.Compiler.Hosted.Link
