/- Executable models of the two lock checks after identity resolution.
   The Rust side consumes a rank table and conflict slices. The compact
   Omega side consumes the expanded 64-bit adjacency rows. -/
namespace Omega.Synchronization.Rust

structure Edge where
  before : Nat
  after : Nat
  aliases : List Nat

def certifiesLockEdge (rank : List Nat) (edge : Edge) : Bool :=
  match rank[edge.before]? with
  | none => false
  | some held =>
    let lower := fun target : Nat =>
      rank[target]?.any fun value => decide (value ≥ 2) && decide (value < held)
    lower edge.after && edge.aliases.all lower

theorem strict_descent {rank : List Nat} {edge : Edge}
    (accepted : certifiesLockEdge rank edge = true)
    {target : Nat} (possible : target = edge.after ∨ target ∈ edge.aliases) :
    (rank[target]?).getD 0 < (rank[edge.before]?).getD 0 := by
  unfold certifiesLockEdge at accepted
  cases held : rank[edge.before]? with
  | none => simp [held] at accepted
  | some value =>
    simp only [held, Bool.and_eq_true, List.all_eq_true] at accepted
    have lower : rank[target]?.any
        (fun actual => decide (actual ≥ 2) && decide (actual < value)) = true := by
      rcases possible with rfl | member
      · exact accepted.1
      · exact accepted.2 target member
    obtain ⟨actual, found, ok⟩ := (Option.any_eq_true _ _).mp lower
    rw [found]
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).2

theorem no_closed_chain {edges : List Edge} {rank : List Nat}
    (accepted : edges.all (certifiesLockEdge rank) = true)
    {blocked : Nat → Prop}
    (covered : ∀ held, blocked held → ∃ edge ∈ edges, edge.before = held ∧
      ∃ target, (target = edge.after ∨ target ∈ edge.aliases) ∧ blocked target) :
    ∀ held, ¬ blocked held := by
  have exclude : ∀ limit held, (rank[held]?).getD 0 < limit → ¬ blocked held := by
    intro limit
    induction limit with
    | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
    | succ limit ih =>
      intro held below stuck
      obtain ⟨edge, member, rfl, target, possible, alsoStuck⟩ := covered held stuck
      have decrease := strict_descent (List.all_eq_true.mp accepted edge member) possible
      exact ih target (Nat.lt_of_lt_of_le decrease (Nat.le_of_lt_succ below)) alsoStuck
  exact fun held => exclude _ held (Nat.lt_succ_self _)

example : certifiesLockEdge [4,3,2] ⟨1, 2, [0]⟩ = false := by decide
example : certifiesLockEdge [4,3,2] ⟨0, 1, [2]⟩ = true := by decide
example : certifiesLockEdge [4,3,2] ⟨0, 1, [3]⟩ = false := by decide

end Omega.Synchronization.Rust

namespace Omega.Synchronization.Compact

abbrev Mask := BitVec 64

def bit (index : Nat) : Mask := (1 : Mask) <<< index

def collect (contribution : Nat → Mask) : Nat → Mask → Mask
  | 0, accumulated => accumulated
  | remaining + 1, accumulated =>
    collect contribution remaining (accumulated ||| contribution remaining)

def unresolved (targets : Nat → Mask) (count : Nat) (pending : Mask) : Mask :=
  collect (fun node => if targets node &&& pending ≠ 0 then pending &&& bit node else 0)
    count 0

def rankLayers (targets : Nat → Mask) (count : Nat) (pending : Mask) : Nat → Bool
  | 0 => pending == 0
  | fuel + 1 =>
    pending == 0 ||
      let next := unresolved targets count pending
      next != pending && rankLayers targets count next fuel

private theorem accumulated_kept {row : Nat → Mask} {index : Nat} (count : Nat)
    {acc : Mask} (present : acc.getLsbD index = true) :
    (collect row count acc).getLsbD index = true := by
  induction count generalizing acc with
  | zero => exact present
  | succ count ih =>
    apply ih
    simp [BitVec.getLsbD_or, present]

private theorem collected {row : Nat → Mask} {index count : Nat}
    (within : index < count) (present : (row index).getLsbD index = true)
    (acc : Mask) : (collect row count acc).getLsbD index = true := by
  induction count generalizing acc with
  | zero => exact False.elim (Nat.not_lt_zero _ within)
  | succ count ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ within) with rfl | smaller
    · rw [collect]
      apply accumulated_kept
      simp [BitVec.getLsbD_or, present]
    · exact ih smaller _

private theorem own_bit {index : Nat} (valid : index < 64) :
    (bit index).getLsbD index = true := by
  unfold bit
  rw [BitVec.getLsbD_shiftLeft, Nat.sub_self]
  simp [valid]

theorem no_closed_chain {targets : Nat → Mask} {count : Nat}
    (fits : count ≤ 64)
    (accepted : rankLayers targets count (collect bit count 0) count = true)
    {blocked : Nat → Prop} (covered : ∀ held, blocked held → held < count)
    (closed : ∀ held, blocked held →
      ∃ target, (targets held).getLsbD target = true ∧ blocked target) :
    ∀ held, ¬ blocked held := by
  have exclude : ∀ fuel pending,
      (∀ held, blocked held → pending.getLsbD held = true) →
      rankLayers targets count pending fuel = true → ∀ held, ¬ blocked held := by
    intro fuel
    induction fuel with
    | zero =>
      intro pending included ok held stuck
      have present := included held stuck
      simp [rankLayers] at ok
      simp [ok] at present
    | succ fuel ih =>
      intro pending included ok held stuck
      have nonempty : pending ≠ 0 := by
        intro empty
        have present := included held stuck
        simp [empty] at present
      simp only [rankLayers, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at ok
      have next := (ok.resolve_left nonempty).2
      refine ih _ ?_ next held stuck
      intro node inGroup
      obtain ⟨target, edge, blockedTarget⟩ := closed node inGroup
      have overlap : targets node &&& pending ≠ 0 := by
        intro empty
        have observed := congrArg (fun mask : Mask => mask.getLsbD target) empty
        simp [BitVec.getLsbD_and, edge, included target blockedTarget] at observed
      apply collected (covered node inGroup)
      simp only [Bool.true_and, ite_eq_left overlap, BitVec.getLsbD_and, included node inGroup,
        own_bit (Nat.lt_of_lt_of_le (covered node inGroup) fits)]
  apply exclude _ _ _ accepted
  intro held stuck
  exact collected (covered held stuck) (own_bit (Nat.lt_of_lt_of_le (covered held stuck) fits)) _

-- Include both orientations of a may-overlap annotation and the
-- requested cell itself, even when it has no explicit self-alias bit.
def possibleHolders (conflicts : Nat → Mask) (count requested : Nat) :=
  collect (fun candidate =>
    if conflicts candidate &&& bit requested ≠ 0 then bit candidate else 0)
    count (conflicts requested ||| bit requested)

def expand (conflicts : Nat → Mask) (count : Nat) :
    List (Nat × Nat) → Nat → Mask
  | [], _ => 0
  | (before, after) :: rest, held =>
    let previous := expand conflicts count rest held
    if before = held then previous ||| possibleHolders conflicts count after else previous

def Overlaps (conflicts : Nat → Mask) (requested target : Nat) : Prop :=
  requested = target ∨ (conflicts requested).getLsbD target = true ∨
    (conflicts target).getLsbD requested = true

private theorem includes_alias {conflicts : Nat → Mask} {count target requested : Nat}
    (fits : count ≤ 64) (valid : requested < count) (within : target < count)
    (possible : Overlaps conflicts requested target) :
    (possibleHolders conflicts count requested).getLsbD target = true := by
  have width := Nat.lt_of_lt_of_le within fits
  rcases possible with rfl | forward | reverse
  · apply accumulated_kept
    rw [BitVec.getLsbD_or, own_bit width, Bool.or_true]
  · apply accumulated_kept
    rw [BitVec.getLsbD_or, forward, Bool.true_or]
  · have intersection : conflicts target &&& bit requested ≠ 0 := by
      intro empty
      have observed := congrArg (fun mask : Mask => mask.getLsbD requested) empty
      simp [BitVec.getLsbD_and, reverse, own_bit (Nat.lt_of_lt_of_le valid fits)] at observed
    apply collected within
    rw [ite_eq_left intersection]
    exact own_bit width

theorem expanded_chain_impossible {count : Nat} {edges : List (Nat × Nat)}
    {conflicts : Nat → Mask} (fits : count ≤ 64)
    (accepted : rankLayers (expand conflicts count edges) count (collect bit count 0) count = true)
    {blocked : Nat → Prop} (covered : ∀ held, blocked held → held < count)
    (closed : ∀ held, blocked held → ∃ requested target, (held, requested) ∈ edges ∧
      requested < count ∧ Overlaps conflicts requested target ∧ blocked target) :
    ∀ held, ¬ blocked held := by
  apply no_closed_chain fits accepted covered
  intro held stuck
  obtain ⟨requested, target, member, valid, possible, busy⟩ := closed held stuck
  refine ⟨target, ?_, busy⟩
  have holder := includes_alias fits valid (covered target busy) possible
  clear closed accepted
  induction edges with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · simp [expand, BitVec.getLsbD_or, holder]
    · obtain ⟨before, after⟩ := head
      simp only [expand]
      split
      · rw [BitVec.getLsbD_or, ih later, Bool.true_or]
      · exact ih later

end Omega.Synchronization.Compact

#print axioms Omega.Synchronization.Rust.no_closed_chain
#print axioms Omega.Synchronization.Compact.no_closed_chain

#print axioms Omega.Synchronization.Compact.expanded_chain_impossible
