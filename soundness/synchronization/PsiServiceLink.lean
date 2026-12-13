namespace Omega.Synchronization.Compiler.Service

-- The installer must not inherit either selector from a previous use of
-- this arena. A boundary declaration is distinct from a resolved callee.
structure Input where
  op : Nat
  contract : Nat
  target : Nat
  declared : Nat
  boundary : Nat → Bool
  values : Nat
  slice : Bool
  dst : Nat
  second : Nat
  selector : Nat

structure Output where
  op : Nat
  slot : Nat
  request : Nat
  provider : Nat
  dst : Nat
  first : Nat
  second : Nat
  selector : Nat
  ending : Nat
  status : Nat

def requirement (x : Input) : Nat := if x.contract = 0 then x.target else x.contract

def binding (x : Input) (slot : Nat) : Bool :=
  let k := requirement x
  if k = 0 ∨ k > x.declared ∨ k ≥ 4096 then x.contract == 0 && slot == 0
  else if x.boundary k then slot == k else slot == 0

-- The wire reserves bit 16 for single-byte console writes. A source
-- selector never supplies that bit, even if its low byte is recognized.
def ioSelector (x : Input) (saved : Nat) : Bool :=
  if x.selector = 0 ∨ x.selector > 23 then false
  else if x.selector ≠ 6 then x.selector == saved
  else if x.target = 0 ∨ x.target > x.values ∨ x.target ≥ 1024 then false
  else if x.slice then saved == x.selector else saved == (x.selector ||| 65536)

theorem selector_exact {x : Input} {saved : Nat} (ok : ioSelector x saved = true) :
    1 ≤ x.selector ∧ x.selector ≤ 23 ∧ saved % 256 = x.selector ∧
    (saved / 65536 = 1 ↔ x.selector = 6 ∧ x.slice = false) ∧
    (x.selector = 6 → 0 < x.target ∧ x.target ≤ x.values ∧ x.target < 1024) := by
  unfold ioSelector at ok
  split at ok
  · contradiction
  split at ok
  · simp at ok; omega
  next isByte =>
    have op : x.selector = 6 := by omega
    split at ok
    · contradiction
    split at ok
    · simp [op] at ok; simp [*] <;> omega
    next other =>
      simp [op] at ok
      change saved = 65542 at ok
      simp [*] <;> omega

-- A proof-only exit is skippable only immediately before the final
-- live Unreachable instruction in the current block.
def skipExit (first offset count live next : Nat) (erased : Bool) : Bool :=
  offset + 2 == count && decide (first + offset < live) &&
  decide (first + offset < 1023) && next == 47 && !erased

theorem trap_last {first offset count live next : Nat} {erased : Bool}
    (ok : skipExit first offset count live next erased = true) :
    first + offset + 1 = first + count - 1 ∧ first + offset + 1 ≤ live ∧
    first + offset + 1 < 1024 ∧ next = 47 ∧ erased = false := by
  simp [skipExit] at ok
  exact ⟨by omega, by omega, by omega, ok.1.2, ok.2⟩

-- The reader passes the block table from the last live block to the
-- first, once for every call, stream operation or exit on the tape.
abbrev Span := Nat × Nat

def covers (i : Nat) (block : Span) : Bool :=
  decide (block.1 ≤ i ∧ i - block.1 < block.2)

def fits (live : Nat) (block : Span) : Prop :=
  block.2 = 0 ∨ (0 < block.1 ∧ block.1 ≤ live ∧ block.2 ≤ live - block.1 + 1)

def owns (i live : Nat) : List Span → Bool → Bool
  | [], found => found
  | (start,count) :: rest, found =>
    if count = 0 then owns i live rest found
    else if start = 0 ∨ start > live ∨ count > live - start + 1 then false
    else if covers i (start,count) then !found && owns i live rest true
    else owns i live rest found

theorem unique_span {i live : Nat} {blocks : List Span} {found : Bool}
    (ok : owns i live blocks found = true) :
    (blocks.filter (covers i)).length + found.toNat = 1 ∧
    ∀ b ∈ blocks, fits live b := by
  induction blocks generalizing found with
  | nil => simp [owns] at ok; simp [ok]
  | cons b rest ih =>
    obtain ⟨start,count⟩ := b
    simp only [owns] at ok
    split at ok
    next empty =>
      obtain ⟨n, valid⟩ := ih ok
      simp [List.filter, empty, covers, fits] at *
      exact ⟨n,valid⟩
    split at ok
    · contradiction
    next valid =>
      have head : fits live (start,count) := by simp [fits]; omega
      have bounds : ∀ b ∈ (start,count) :: rest, fits live b := by
        intro b mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact head
        split at ok
        · exact (ih (Bool.and_eq_true _ _ |>.mp ok).2).2 b m
        · exact (ih ok).2 b m
      refine ⟨?_, bounds⟩
      split at ok
      next hit =>
        simp at ok
        have n := (ih ok.2).1
        simpa [List.filter, hit, ok.1] using n
      next miss =>
        simpa [List.filter, miss] using (ih ok).1

theorem live_site {i live : Nat} {blocks : List Span}
    (ok : owns i live blocks false = true) :
    (blocks.filter (covers i)).length = 1 ∧ 0 < i ∧ i ≤ live := by
  obtain ⟨num, valid⟩ := unique_span ok
  have n : (blocks.filter (covers i)).length = 1 := by simpa using num
  have present : blocks.filter (covers i) ≠ [] := by
    intro empty
    simp [empty] at n
  obtain ⟨⟨start,count⟩, member⟩ := List.exists_mem_of_ne_nil _ present
  obtain ⟨mem, hit⟩ := List.mem_filter.mp member
  have bounds := valid _ mem
  simp [covers, fits] at hit bounds
  exact ⟨n, by omega, by omega⟩

#print axioms unique_span
#print axioms live_site

def operation (x : Input) (y : Output) : Bool :=
  let call := y.op == 33 || y.op == 34
  if y.request != 0 || y.provider != 0 then false
  else if ((x.op == 13) != call) || y.op == 35 then false
  else if call then binding x y.slot
  else if y.slot != 0 then false
  else if x.op != 38 then y.op != 185
  else y.op == 185 && x.dst == y.dst && x.target == y.first &&
    x.second == y.second && ioSelector x y.selector

def check (x : Input) (y : Output) (before after : Nat) : Bool :=
  if x.op = 58 then y.ending == 17 && y.status == x.target && after == before
  else if y.ending = 17 ∨ after < before ∨ after ≥ 4096 then false
  else if after = before then x.op != 38 && x.op != 13
  else if after ≠ before + 1 then false
  else operation x y

variable {x : Input} {y : Output} {a b : Nat}

theorem exit_exact (ok : check x y a b = true) :
    (x.op = 58 ↔ y.ending = 17) ∧ (x.op = 58 → y.status = x.target ∧ b = a) := by
  unfold check at ok
  split at ok
  · simp_all
  · split at ok <;> simp_all

theorem emitted (ok : check x y a b = true) (site : x.op = 13 ∨ x.op = 38) :
    b = a + 1 ∧ b < 4096 ∧ operation x y = true := by
  unfold check at ok
  split at ok
  · omega
  split at ok
  · contradiction
  split at ok
  · simp at ok; omega
  split at ok
  · contradiction
  exact ⟨by omega, by omega, ok⟩

theorem io_exact (ok : check x y a b = true) (io : x.op = 38) :
    y.request = 0 ∧ y.provider = 0 ∧ y.slot = 0 ∧ y.op = 185 ∧
    x.dst = y.dst ∧ x.target = y.first ∧ x.second = y.second ∧ ioSelector x y.selector = true := by
  have op := (emitted ok (.inr io)).2.2
  simp [operation, io] at op
  grind

theorem slot_exact (ok : check x y a b = true) (call : x.op = 13) :
    y.request = 0 ∧ y.provider = 0 ∧ (y.op = 33 ∨ y.op = 34) ∧
    (x.contract ≠ 0 → x.contract ≤ x.declared ∧ x.contract < 4096) ∧
    y.slot = (if 0 < requirement x ∧ requirement x ≤ x.declared ∧
      requirement x < 4096 ∧ x.boundary (requirement x) then requirement x else 0) := by
  have op := (emitted ok (.inl call)).2.2
  simp [operation, call, binding, requirement] at op ⊢
  grind

#print axioms selector_exact
#print axioms trap_last
#print axioms exit_exact
#print axioms emitted
#print axioms io_exact
#print axioms slot_exact
end Omega.Synchronization.Compiler.Service
