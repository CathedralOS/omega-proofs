import PsiMandatory

namespace Omega.Synchronization.Compiler.SelfFetch

-- Ordinary PSITERM operation tags. These numbers are a different wire
-- vocabulary from compact projection rows. The source check renders the
-- positive lists below into the three guard definitions in engine.omg.
def direct : List Nat := [33,34,39,41,50]
def ordinary : List (List Nat) := [
  [45,65,99,153], [58,59,60,86,100,106], [95,96,104,77,107], [81,92,97,144,147],
  List.range' 1 32, [37,38,40,42,43,44,46,47], [62,64,66,68,69,70,75,78,79],
  [83,84,85,89,90,91,94,98], [101,102,103,105,108,111], List.range' 112 7,
  [124,138,140,151,152,155,157,159]]
def exits : List Nat := [2,4,13,14,15,16,18]

-- The non-neutral operation arms of sync_observe_operation, including
-- both atomic forms regardless of ordering. Unknown tags are excluded
-- independently by the positive lists above.
def effects : List Nat :=
  [35,139,93,131,119,127,129,130,128,36,121,126,133,134,135,136,137,154,145,158,146]

structure Site where
  tag : Nat
  -- A suspension crossing for an operation, assembly for a terminator.
  extra : Bool
  -- Direct operations and InvokeNoNormal read the callee from the payload.
  callee : Option Nat
  stop : Nat
  deriving DecidableEq, Repr

def accepts (machines : List Nat) (exit : Bool) (s : Site) : Bool :=
  !s.extra && (if (if exit then s.tag == 19 else direct.contains s.tag) then
    s.callee.any machines.contains
  else if exit then exits.contains s.tag else ordinary.flatten.contains s.tag)

-- Independent of acceptance, external completion and any unmodeled
-- terminator have an effect. A bare neutral row cannot justify a call.
def maySync (exit : Bool) (s : Site) : Bool :=
  s.extra || (if exit then !(s.tag == 19 || exits.contains s.tag)
    else effects.contains s.tag)

def calls (exit : Bool) (s : Site) : Bool :=
  if exit then s.tag == 19 else direct.contains s.tag

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem disjoint :
    (direct ++ ordinary.flatten).all (fun t => !effects.contains t) = true := by decide

theorem policy {machines exit s} (ok : accepts machines exit s = true) :
    maySync exit s = false ∧
    (calls exit s = true → ∃ m ∈ machines, s.callee = some m) := by
  have h := Bool.and_eq_true _ _ |>.mp ok
  have clear : s.extra = false := by simpa using h.1
  have localTarget : (s.callee.any machines.contains = true) →
      ∃ m ∈ machines, s.callee = some m := by
    cases c : s.callee <;> simp
  have pure : s.tag ∈ direct ++ ordinary.flatten → s.tag ∉ effects :=
    fun mem => by simpa using List.all_eq_true.mp disjoint _ mem
  have side := h.2
  cases exit with
  | false =>
    by_cases call : s.tag ∈ direct
    · have mem := call
      exact ⟨by simp [maySync, clear, pure (List.mem_append_left _ mem)],
        fun _ => localTarget (by simpa [call] using side)⟩
    · have mem : s.tag ∈ ordinary.flatten := by simpa [call] using side
      exact ⟨by simp [maySync, clear, pure (List.mem_append_right _ mem)],
        by simp [calls, call]⟩
  | true =>
    by_cases call : s.tag = 19
    · exact ⟨by simp [maySync, clear, call], fun _ => localTarget (by simpa [call] using side)⟩
    · have mem : s.tag ∈ exits := by simpa [call] using side
      simp [maySync, calls, clear, call, mem]

-- Both reads below refer to one immutable semantic slice. A failed
-- payload/result/argument decode supplies none. The projection of actual
-- bytes and frame storage to these functions is a trust boundary.
structure PC where
  owner : Nat
  block : Nat
  offset : Nat
  left : Nat
  deriving DecidableEq, Repr

def PC.next (pc : PC) (s : Site) : PC := { pc with offset := s.stop, left := pc.left - 1 }

structure Image where
  machines : List Nat
  complete : Bool
  slots : Bool
  rows : List Nat
  -- Start after the block parameters and operation count.
  entry : Nat → Nat → Option (Nat × Nat)
  -- The flag selects the operation reader or the terminator reader.
  read : Bool → Nat → Option Site
  limit : Nat → Nat

def fetch (p : Image) (pc : PC) := p.read (pc.left == 0) pc.offset

-- Synthetic tests share indexing, never dispatch. In particular induction
-- over the index alone cannot exclude an indexed boundary or atomic.
def indexable (p : Image) (pc : PC) (s : Site) : Bool :=
  accepts p.machines (pc.left == 0) s ||
  (pc.left != 0 && !s.extra && [35,93,131].contains s.tag)

-- A successful index walk covers exactly the listed operations and exit.
inductive Scanned (p : Image) : PC → Prop where
  | last {pc s} (done : pc.left = 0) (read : fetch p pc = some s)
      (ok : indexable p pc s = true) : Scanned p pc
  | more {pc s} (ops : pc.left ≠ 0) (read : fetch p pc = some s)
      (ok : indexable p pc s = true) (tail : Scanned p (pc.next s)) : Scanned p pc

-- Executable counterpart of the indexer's count-directed walk. The
-- count is read from the indexed block header and includes no terminator.
def scan (p : Image) : Nat → PC → Bool
  | 0, pc => (fetch p pc).any (indexable p pc)
  | n + 1, pc => (fetch p pc).any fun site =>
    indexable p pc site && scan p n (pc.next site)

theorem scan_sound {p pc n} (count : pc.left = n) (ok : scan p n pc = true) :
    Scanned p pc := by
  induction n generalizing pc with
  | zero =>
    simp only [scan] at ok
    obtain ⟨s, found, valid⟩ : ∃ s, fetch p pc = some s ∧ indexable p pc s = true := by cases h : fetch p pc <;> simp_all
    exact .last count found valid
  | succ n ih =>
    simp only [scan] at ok
    obtain ⟨s, found, valid⟩ : ∃ s, fetch p pc = some s ∧ (indexable p pc s && scan p n (pc.next s)) = true := by cases h : fetch p pc <;> simp_all
    obtain ⟨accepted, tail⟩ := Bool.and_eq_true _ _ |>.mp valid
    exact .more (by omega) found accepted (ih (by simp [PC.next, count]) tail)

-- Only block entry and a successful fetch can establish a position. In
-- particular an arbitrary interior offset within the machine cannot.
inductive Indexed (p : Image) : PC → Prop where
  | entry {pc} (owner : pc.owner ∈ p.machines)
      (start : p.entry pc.owner pc.block = some (pc.offset, pc.left))
      (scan : Scanned p pc) : Indexed p pc
  | advance {pc s} (prev : Indexed p pc) (ops : pc.left ≠ 0)
      (read : fetch p pc = some s) : Indexed p (pc.next s)

theorem suffix_checked {p pc} (atPC : Indexed p pc) : Scanned p pc := by
  induction atPC with
  | entry _ _ checked => exact checked
  | advance _ ops read ih =>
    cases ih with
    | last done => exact (ops done).elim
    | more _ found _ tail =>
      rw [read] at found
      cases found
      exact tail

-- Recompute the exact address from the first operation and its ordinal.
-- Dispatch need not perform this linear walk on every instruction.
def replay (p : Image) : Nat → PC → Option PC
  | 0, start => some start
  | n + 1, start => do
    let pc ← replay p n start
    let site ← fetch p pc
    return pc.next site

theorem exact_position {p pc} (here : Indexed p pc) :
    ∃ offset count, p.entry pc.owner pc.block = some (offset, count) ∧ pc.left ≤ count ∧
      replay p (count - pc.left) ⟨pc.owner,pc.block,offset,count⟩ = some pc := by
  induction here with
  | @entry pc _ start _ =>
    exact ⟨pc.offset, pc.left, start, Nat.le_refl _, by simp [replay]⟩
  | @advance pc site _ ops read ih =>
    obtain ⟨offset, count, start, bound, atPC⟩ := ih
    have ordinal : count - (pc.next site).left = count - pc.left + 1 := by
      simp only [PC.next]
      omega
    refine ⟨offset, count, start, by simp only [PC.next]; omega, ?_⟩
    rw [ordinal, replay]
    change (replay p (count - pc.left) ⟨pc.owner,pc.block,offset,count⟩ >>= _) = _
    rw [atPC]
    simp [read]

-- The same machine, block and remaining count can never designate two
-- byte addresses, including across recursive activations and restoration.
theorem unique_address {p a b} (left : Indexed p a) (right : Indexed p b)
    (owner : a.owner = b.owner) (block : a.block = b.block) (count : a.left = b.left) :
    a.offset = b.offset := by
  obtain ⟨oa, na, ea, _, ra⟩ := exact_position left
  obtain ⟨ob, nb, eb, _, rb⟩ := exact_position right
  rw [owner, block] at ea
  rw [ea] at eb
  cases eb
  rw [owner, block, count] at ra
  rw [ra] at rb
  cases rb
  rfl

def dispatch (p : Image) (pc : PC) : Option Site := do
  let s ← fetch p pc
  guard (pc.offset < s.stop && s.stop ≤ p.limit pc.owner)
  guard (accepts p.machines (pc.left == 0) s)
  return s

theorem exact_fetch {p pc s} (ok : dispatch p pc = some s) :
    fetch p pc = some s ∧ pc.offset < s.stop ∧ s.stop ≤ p.limit pc.owner ∧
    accepts p.machines (pc.left == 0) s = true := by
  unfold dispatch at ok
  cases h : fetch p pc with
  | none => simp [h] at ok
  | some t =>
    by_cases range : pc.offset < t.stop ∧ t.stop ≤ p.limit pc.owner
    · by_cases good : accepts p.machines (pc.left == 0) t = true
      · have eq : t = s := by simpa [h, guard, range.1, range.2, good] using ok
        subst t
        exact ⟨rfl, range.1, range.2, good⟩
      · simp [h, guard, range.1, range.2, good] at ok; cases ok
    · simp [h, guard, range] at ok; cases ok

-- Overapproximate the interpreter by arbitrary indexed branch targets
-- within the machine. A call must enter the exact local callee. Errors,
-- exhaustion and rejection never create a new dispatch position.
def Start (p : Image) (pc : PC) :=
  pc.owner ∈ p.machines ∧ p.entry pc.owner pc.block = some (pc.offset, pc.left) ∧ scan p pc.left pc = true

-- InvokeNoNormal cannot return to any saved instruction. Model the
-- abnormal return as a terminal sink with no further fetch.
def save (pc : PC) (s : Site) (rest : List PC) :=
  if pc.left = 0 then [] else pc.next s :: rest

inductive Reach (p : Image) : List PC → Prop where
  | launch {pc} (gate : Mandatory.selfHost p.complete p.slots p.rows = true)
      (start : Start p pc) : Reach p [pc]
  | advance {pc rest s} (before : Reach p (pc :: rest)) (ok : dispatch p pc = some s)
      (ops : pc.left ≠ 0) (localOp : calls false s = false) : Reach p (pc.next s :: rest)
  | invoke {pc rest s target} (before : Reach p (pc :: rest)) (ok : dispatch p pc = some s)
      (call : calls (pc.left == 0) s = true) (id : s.callee = some target.owner)
      (start : Start p target) : Reach p (target :: save pc s rest)
  | branch {pc rest s target} (before : Reach p (pc :: rest)) (ok : dispatch p pc = some s)
      (exit : pc.left = 0) (jump : s.tag ∈ [14,15,16]) (owner : pc.owner = target.owner)
      (start : Start p target) : Reach p (target :: rest)
  | pop {pc rest s} (before : Reach p (pc :: rest)) (ok : dispatch p pc = some s)
      (exit : pc.left = 0) (ret : s.tag ∈ [2,13,18]) : Reach p rest

private theorem entry_ok {p pc} (start : Start p pc) : Indexed p pc :=
  .entry start.1 start.2.1 (scan_sound rfl start.2.2)

theorem invariant {p stack} (path : Reach p stack) :
    Mandatory.selfHost p.complete p.slots p.rows = true ∧ ∀ pc ∈ stack, Indexed p pc := by
  induction path with
  | launch gate start => exact ⟨gate, by simpa using entry_ok start⟩
  | advance _ ok ops _ ih =>
    obtain ⟨gate, all⟩ := ih
    rw [List.forall_mem_cons] at all
    exact ⟨gate, List.forall_mem_cons.mpr ⟨.advance all.1 ops (exact_fetch ok).1, all.2⟩⟩
  | invoke _ ok _ _ start ih =>
    obtain ⟨gate, all⟩ := ih
    rw [List.forall_mem_cons] at all
    refine ⟨gate, List.forall_mem_cons.mpr ⟨entry_ok start, ?_⟩⟩
    unfold save
    split
    · simp
    · exact List.forall_mem_cons.mpr ⟨.advance all.1 (by assumption) (exact_fetch ok).1, all.2⟩
  | branch _ _ _ _ _ start ih =>
    exact ⟨ih.1, List.forall_mem_cons.mpr ⟨entry_ok start, (List.forall_mem_cons.mp ih.2).2⟩⟩
  | pop _ _ _ _ ih => exact ⟨ih.1, (List.forall_mem_cons.mp ih.2).2⟩

-- For all finite prefixes, including recursion and saved continuations.
-- A fetched blocking instruction would refute the local policy even if
-- its producer omitted it from the whole-image summary.
theorem no_escape {p pc rest s} (path : Reach p (pc :: rest)) (ok : dispatch p pc = some s) :
    Scanned p pc ∧ fetch p pc = some s ∧ maySync (pc.left == 0) s = false ∧
    (calls (pc.left == 0) s = true → ∃ m ∈ p.machines, s.callee = some m) := by
  have exactSite := exact_fetch ok
  exact ⟨suffix_checked (List.forall_mem_cons.mp (invariant path).2).1, exactSite.1,
    policy exactSite.2.2.2⟩

theorem no_blocked_group {p stack} (path : Reach p stack) (blocked : Nat → Prop) :
    ¬ Compatibility.BlockWitness p.rows blocked :=
  Mandatory.no_blocked_group (invariant path).1 blocked

example : accepts [7] false ⟨33,false,some 7,20⟩ = true := by decide
example : accepts [7] false ⟨33,false,some 8,20⟩ = false := by decide
example : accepts [7] true ⟨19,false,some 7,20⟩ = true := by decide
example : accepts [7] true ⟨19,false,none,20⟩ = false := by decide
example : accepts [7] false ⟨1,true,none,20⟩ = false := by decide
example : accepts [7] true ⟨2,true,none,20⟩ = false := by decide
example : accepts [7] true ⟨17,false,some 7,20⟩ = false := by decide
example : accepts [7] false ⟨255,false,none,20⟩ = false := by decide

#print axioms policy
#print axioms scan_sound
#print axioms exact_position
#print axioms unique_address
#print axioms suffix_checked
#print axioms exact_fetch
#print axioms invariant
#print axioms no_escape
#print axioms no_blocked_group

end Omega.Synchronization.Compiler.SelfFetch
