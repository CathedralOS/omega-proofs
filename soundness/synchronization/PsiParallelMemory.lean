import PsiParallelISA

namespace Omega.Synchronization.Parallel

-- Addresses index aligned 32-bit sync words, each constrained to 0 or 1.
-- Ordinary addresses belong to a separate, per-core private region.
abbrev Cells := Nat → Bool

def replace (m : Cells) (addr : Nat) (v : Bool) : Cells :=
  fun i => if i = addr then v else m i

structure Store where
  offset : Nat
  value : Nat

structure Memory (n : Nat) where
  cells : Cells
  privateWords : Fin n → Nat → Nat
  buffers : Fin n → List Store

def initialMemory (n : Nat) : Memory n :=
  ⟨fun _ => false, fun _ _ => 0, fun _ => []⟩

variable {n : Nat}

def enqueue (m : Memory n) (i : Fin n) (w : Store) : Memory n :=
  { m with buffers := fun j => if j = i then m.buffers i ++ [w] else m.buffers j }

-- A private load forwards the newest matching buffered value. Unrelated
-- stores can remain buffered when the load completes.
def privateLoad (m : Memory n) (i : Fin n) (addr : Nat) : Nat :=
  match (m.buffers i).reverse.find? (fun w => w.offset == addr) with
  | some w => w.value
  | none => m.privateWords i addr

private def commit (m : Memory n) (i : Fin n) (w : Store) : Memory n :=
  { m with privateWords := fun j a =>
      if j = i ∧ a = w.offset then w.value else m.privateWords j a }

private def retire (m : Memory n) (i : Fin n) (w : Store) (rest : List Store) : Memory n :=
  { commit m i w with buffers := fun j => if j = i then rest else m.buffers j }

-- On x86 the buffer is FIFO. A background flush must use its head.
-- The ARM profile has no ordinary shared program data. Private stores
-- there are observed directly by their issuing core.
inductive Background : Arch → Memory n → Memory n → Prop where
  | buffer (m : Memory n) (i : Fin n) (w : Store) :
      Background .x64 m (enqueue m i w)
  | flush {m : Memory n} {i : Fin n} {w : Store} {ws : List Store}
      (head : m.buffers i = w :: ws) :
      Background .x64 m (retire m i w ws)
  | load {m : Memory n} {i : Fin n} {a v : Nat} (seen : privateLoad m i a = v) :
      Background .x64 m m
  | privateStore (m : Memory n) (i : Fin n) (w : Store) :
      Background .arm64 m (commit m i w)
  | privateRead {m : Memory n} {i : Fin n} {a v : Nat} (seen : m.privateWords i a = v) :
      Background .arm64 m m

theorem background_cells {arch : Arch} {m m' : Memory n} (h : Background arch m m') :
    m'.cells = m.cells := by
  cases h <;> rfl

private def flushAll (i : Fin n) (m : Memory n) : List Store → Memory n
  | [] => m
  | w :: ws => flushAll i (retire m i w ws) ws

def drain (m : Memory n) (i : Fin n) : Memory n := flushAll i m (m.buffers i)

private def beforeAtomic (arch : Arch) (m : Memory n) (i : Fin n) : Memory n :=
  match arch with
  | .x64 => drain m i
  | .arm64 => m

-- X86 LOCK BTS/BTR and LOCK XADD 0 drain older private stores first.
-- ARM SWPAL and LDAR require a coherent observation point for each cell.
-- The host contract supplies a serialization of these observations that
-- respects each worker's program order. Per-location coherence alone
-- would not justify such an order for arbitrary ARM programs.
def atomic (arch : Arch) (m : Memory n) (i : Fin n) (op : OpKind) (addr : Nat) :
    Option (Bool × Memory n) := do
  let base := beforeAtomic arch m i
  let (old, new) ← perform arch op (base.cells addr)
  return (old, { base with cells := replace base.cells addr new })

theorem forwarded (m : Memory n) (i : Fin n) (w : Store) :
    privateLoad (enqueue m i w) i w.offset = w.value := by
  simp [privateLoad, enqueue]

theorem bypass (m : Memory n) (i : Fin n) (w : Store) (a : Nat) (different : w.offset ≠ a) :
    privateLoad (enqueue m i w) i a = privateLoad m i a := by
  simp [privateLoad, enqueue, different]

inductive BackgroundSteps (arch : Arch) : Memory n → Memory n → Prop where
  | refl (m : Memory n) : BackgroundSteps arch m m
  | more {m b c : Memory n} (first : Background arch m b) (rest : BackgroundSteps arch b c) :
      BackgroundSteps arch m c

theorem background_stable {arch : Arch} {m m' : Memory n} (h : BackgroundSteps arch m m') :
    m'.cells = m.cells := by
  induction h with
  | refl => rfl
  | more first _ ih => exact ih.trans (background_cells first)

-- The drain is a legal sequence of head flushes. It does not remove
-- pending stores from any other core.
theorem drain_fifo (m : Memory n) (i : Fin n) :
    BackgroundSteps .x64 m (drain m i) ∧ (drain m i).buffers i = [] ∧
      ∀ j, j ≠ i → (drain m i).buffers j = m.buffers j := by
  have aux (ws : List Store) (s : Memory n) (aligned : s.buffers i = ws) :
      BackgroundSteps .x64 s (flushAll i s ws) ∧ (flushAll i s ws).buffers i = [] ∧
        ∀ j, j ≠ i → (flushAll i s ws).buffers j = s.buffers j := by
    induction ws generalizing s with
    | nil => exact ⟨.refl _, aligned, fun _ _ => rfl⟩
    | cons w ws ih =>
      obtain ⟨path, empty, others⟩ := ih (retire s i w ws) (by simp [retire])
      refine ⟨.more (.flush aligned) path, empty, ?_⟩
      intro j outside
      rw [flushAll, others j outside]
      simp [retire, outside]
  exact aux _ m rfl

private theorem effect (arch : Arch) (m : Memory n) (i : Fin n) (op : OpKind) (addr : Nat) :
    atomic arch m i op addr =
      some (m.cells addr, { beforeAtomic arch m i with
        cells := replace m.cells addr (written op (m.cells addr)) }) := by
  have same : (beforeAtomic arch m i).cells = m.cells := by
    cases arch with
    | x64 => exact background_stable (drain_fifo m i).1
    | arm64 => rfl
  simp [atomic, perform_exact, same]

theorem atomic_exact (arch : Arch) (m : Memory n) (i : Fin n) (op : OpKind) (addr : Nat) :
    ∃ m', atomic arch m i op addr = some (m.cells addr, m') ∧
      m'.cells = replace m.cells addr (written op (m.cells addr)) :=
  ⟨_, effect arch m i op addr, rfl⟩

-- A distinct word index denotes four distinct byte positions. The
-- allocator must supply a four-byte aligned base with space for all cells.
theorem disjoint_bytes {a b u v : Nat} (apart : a ≠ b) (left : u < 4) (right : v < 4) :
    4 * a + u ≠ 4 * b + v := by
  omega

variable {arch : Arch} {m m' later : Memory n} {i : Fin n} {op : OpKind}
variable {addr : Nat} {old : Bool}

theorem x64_drains (ran : atomic .x64 m i op addr = some (old, m')) :
    m'.buffers i = [] ∧ m'.privateWords = (drain m i).privateWords ∧
      ∀ j, j ≠ i → m'.buffers j = m.buffers j := by
  rw [effect] at ran
  cases ran
  exact ⟨(drain_fifo m i).2.1, rfl, (drain_fifo m i).2.2⟩

theorem arm_private (ran : atomic .arm64 m i op addr = some (old, m')) :
    m'.privateWords = m.privateWords ∧ m'.buffers = m.buffers := by
  rw [effect] at ran
  cases ran
  exact ⟨rfl, rfl⟩

-- The very next atomic observation of this word, by any core, sees
-- this effect. Arbitrary intervening private operations do not matter.
theorem atomic_visible (ran : atomic arch m i op addr = some (old, m'))
    (between : BackgroundSteps arch m' later) (j : Fin n) (next : OpKind) :
    old = m.cells addr ∧ m'.cells addr = written op old ∧
      ∃ final, atomic arch later j next addr = some (written op old, final) := by
  rw [effect] at ran
  cases ran
  have seen : later.cells addr = written op (m.cells addr) := by
    rw [background_stable between]
    simp [replace]
  refine ⟨rfl, by simp [replace], ?_⟩
  obtain ⟨final, actual, _⟩ := atomic_exact arch later j next addr
  exact ⟨final, by rw [actual, seen]⟩

theorem other_cell (ran : atomic arch m i op addr = some (old, m'))
    {other : Nat} (apart : other ≠ addr) : m'.cells other = m.cells other := by
  rw [effect] at ran
  cases ran
  simp [replace, apart]

#print axioms background_cells
#print axioms forwarded
#print axioms bypass
#print axioms background_stable
#print axioms drain_fifo
#print axioms atomic_exact
#print axioms disjoint_bytes
#print axioms x64_drains
#print axioms arm_private
#print axioms atomic_visible
#print axioms other_cell

end Omega.Synchronization.Parallel
