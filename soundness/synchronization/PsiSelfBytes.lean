import PsiSelfFetch

namespace Omega.Synchronization.Compiler.SelfBytes
open SelfFetch

-- A byte slice in wire order. Failures never dispatch, so only successful
-- reads need cursors. The host slice length fits u64. Model codec_bytes'
-- u64_at as eight consecutive little-endian bytes.
abbrev Bytes := List UInt8

def little (b : Bytes) : Nat → Nat → Option Nat
  | _, 0 => some 0
  | i, n+1 => do
    let x ← b[i]?
    let xs ← little b (i+1) n
    return x.toNat + 256 * xs

def readId (b : Bytes) (i : Nat) : Option Nat := do
  let m ← little b i 8
  if m = 0 then none else some m

def flag (b : Bytes) (i : Nat) : Option Bool := do
  let x ← b[i]?
  if x = 0 then some false else if x = 1 then some true else none

-- read_bool for exit assembly, read_optional_id for operation crossings.
-- Reject malformed presence even when the reader's failure value is false.
def trailer (b : Bytes) (exit : Bool) (i : Nat) : Option (Bool × Nat) := do
  let yes ← flag b i
  if yes && !exit then
    let _ ← readId b (i+1)
    return (true,i+9)
  return (yes,i+1)

theorem absent {b exit i n} (ok : trailer b exit i = some (false,n)) :
    b[i]? = some 0 ∧ n = i + 1 := by
  cases h : flag b i with
  | none => simp [trailer, h] at ok
  | some yes =>
    cases yes with
    | true => cases exit <;> simp [trailer, h, Option.bind_eq_some_iff] at ok
    | false =>
      simp [trailer, h] at ok
      refine ⟨?_, ok.symm⟩
      simp [flag, Option.bind_eq_some_iff] at h
      exact h

-- The operation ID or no-normal edge ID, optional u32 reach and optional
-- contract ID have identical grammar. The next field is result or callee.
def afterIds (b : Bytes) (i : Nat) : Option Nat := do
  let _ ← readId b i
  let reach ← flag b (i+8)
  let j := if reach then i+13 else i+9
  let (_, k) ← trailer b false j
  return k

-- The value/place declaration reader and complete kind-specific payload
-- skipper (including the transfer check on 19) remain external. They return
-- the next offset on success, never a tag, callee or absence judgment.
structure Skip where
  result : Bytes → Nat → Nat → Option Nat
  payload : Bytes → Bool → Nat → Nat → Option Nat

def tagAt (k : Skip) (b : Bytes) (exit : Bool) (i : Nat) : Option Nat := do
  if exit then return i
  let j ← afterIds b i
  let result ← b[j]?
  if result = 0 then return j+1
  if result = 1 || result = 2 then k.result b result.toNat (j+1) else none

def targetAt (b : Bytes) (exit : Bool) (payload : Nat) : Option Nat :=
  if exit then afterIds b payload else some payload

def read (k : Skip) (b : Bytes) (exit : Bool) (i : Nat) : Option Site := do
  let t ← tagAt k b exit i
  guard (i ≤ t)
  let tag ← b[t]?
  let stop ← k.payload b exit tag.toNat (t+1)
  guard (t < stop)
  let (extra, next) ← trailer b exit stop
  let callee := if (if exit then tag.toNat == 19 else direct.contains tag.toNat)
    then targetAt b exit (t+1) >>= fun j =>
      if t < j ∧ j + 8 ≤ stop then readId b j else none
    else none
  return ⟨tag.toNat, extra, callee, next⟩

theorem bound {p : Image} {k b pc s}
    (ok : dispatch {p with read := read k b} pc = some s) :
    let exit := pc.left == 0
    ∃ t x e, pc.offset ≤ t ∧ t < e ∧ tagAt k b exit pc.offset = some t ∧ b[t]? = some x ∧ x.toNat = s.tag ∧
      k.payload b exit s.tag (t+1) = some e ∧ b[e]? = some 0 ∧
      s.stop = e+1 ∧ (pc.next s).offset = e+1 ∧ s.stop ≤ b.length ∧
      (calls exit s = true → ∃ m ∈ p.machines, ∃ j,
        t < j ∧ j + 8 ≤ e ∧ s.callee = some m ∧ targetAt b exit (t+1) = some j ∧ little b j 8 = some m ∧ m ≠ 0) := by
  obtain ⟨found, _, _, accepted⟩ := exact_fetch ok
  have clear : s.extra = false := by simpa using (Bool.and_eq_true _ _ |>.mp accepted).1
  have localTarget := (policy accepted).2
  simp only [fetch, read, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨t, atTag, _, tagBound, x, tag, e, stop, _, payloadBound, ⟨extra,n⟩, tail, rfl⟩ := found
  have first : pc.offset ≤ t := by
    by_cases h : pc.offset ≤ t
    · exact h
    simp [guard, h] at tagBound
  have last : t < e := by
    by_cases h : t < e
    · exact h
    simp [guard, h] at payloadBound
  change extra = false at clear
  subst extra
  obtain ⟨abs, rfl⟩ := absent tail
  refine ⟨t,x,e,first,last,atTag,tag,rfl,stop,abs,rfl,rfl,List.getElem?_eq_some_iff.mp abs |>.choose, ?_⟩
  intro call
  obtain ⟨m, mem, found⟩ := localTarget call
  refine ⟨m,mem,?_⟩
  have same := found
  simp only [calls] at call
  simp only [call, ite_true, bind, Option.bind_eq_some_iff, readId] at found
  obtain ⟨j, atJ, target⟩ := found
  split at target
  · rename_i inside
    simp only [Option.bind_eq_some_iff] at target
    obtain ⟨v, le, good⟩ := target
    split at good
    · contradiction
    · cases good
      exact ⟨j, inside.1, inside.2, same, atJ, le, by assumption⟩
  · contradiction

-- Reader unit tests. The test skipper ends synthetic payloads immediately
-- after a direct callee or the prefix and callee of an InvokeNoNormal.
private def probe (exit : Bool) (bytes : Bytes) : Option Site :=
  let k : Skip := ⟨fun _ _ _ => none, fun _ term tag i =>
    some (i + (if term then if tag = 19 then 18 else 0
      else if direct.contains tag then 8 else 0))⟩
  let p : Image := ⟨[513],true,false,[0],fun _ _ => none,read k bytes,fun _ => bytes.length⟩
  dispatch p ⟨513,1,0,if exit then 0 else 1⟩

private def head : Bytes := [1,0,0,0,0,0,0,0,0,0,0]
private def id513 : Bytes := [1,2,0,0,0,0,0,0]

example : probe true [13,0] = some ⟨13,false,none,2⟩ := by decide
example : probe true [13,1] = none := by decide
example : probe true [13,2] = none := by decide
example : probe true [13] = none := by decide
example : probe false (head ++ [1,0]) = some ⟨1,false,none,13⟩ := by decide
example : probe false (head ++ [1,1] ++ id513) = none := by decide
example : probe false (head ++ [1,1]) = none := by decide
example : probe false (head ++ [1,2]) = none := by decide
example : probe false (head ++ [1]) = none := by decide
example : probe false (head ++ [33] ++ id513 ++ [0]) = some ⟨33,false,some 513,21⟩ := by decide
example : probe false (head ++ [33,2,1,0,0,0,0,0,0,0]) = none := by decide
example : probe true (19 :: head.take 10 ++ id513 ++ [0]) = some ⟨19,false,some 513,20⟩ := by decide
example : readId (List.replicate 8 0) 0 = none := by decide
example : readId [1,2,0,0,0,0,0] 0 = none := by decide
example : trailer (1 :: id513) false 0 = some (true,9) := by decide
example : trailer [1] false 0 = none := by decide

-- The table supplies only the block header address. Keep the
-- parameter skipper and the value binder independent. Even a successful
-- binder cannot choose another instruction or a shorter suffix.
structure Blocks where
  locate : Nat → Nat → Option Nat
  params : Bytes → Nat → Nat → Nat → Option Nat
  bind : Bytes → Nat → Nat → Nat → Option (Nat × Nat)

def blockEntry (d : Blocks) (b : Bytes) (owner block : Nat) : Option (Nat × Nat) := do
  let i ← d.locate owner block
  let id ← readId b i
  guard (id = block)
  let j ← d.params b owner block (i+8)
  guard (i+8 ≤ j)
  let n ← little b j 4
  let (first, left) ← d.bind b owner block (i+8)
  guard (first = j+4 ∧ left = n)
  return (first, left)

def image (p : Image) (d : Blocks) (k : Skip) (b : Bytes) :=
  {p with entry := blockEntry d b, read := read k b}

-- All active and saved frame positions derive from the ID and the
-- four-byte operation count in this same immutable slice. This includes
-- a restored caller whose next instruction is the block exit.
theorem frame {p d k b stack pc} (path : Reach (image p d k b) stack) (live : pc ∈ stack) :
    ∃ i j n, d.locate pc.owner pc.block = some i ∧
      readId b i = some pc.block ∧ i+8 ≤ j ∧
      d.params b pc.owner pc.block (i+8) = some j ∧ little b j 4 = some n ∧
      d.bind b pc.owner pc.block (i+8) = some (j+4, n) ∧ pc.left ≤ n ∧
      replay (image p d k b) (n-pc.left) ⟨pc.owner,pc.block,j+4,n⟩ = some pc := by
  obtain ⟨first, left, ok, le, pos⟩ := exact_position ((invariant path).2 pc live)
  change blockEntry d b pc.owner pc.block = some (first,left) at ok
  simp only [blockEntry, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ok
  obtain ⟨i, loc, id, atId, _, same, j, params, _, order, n, count, ⟨f,l⟩, binder, _, matchStart, result⟩ := ok
  change (f,l) = (first,left) at result
  cases result
  have eq : id = pc.block := by
    by_cases h : id = pc.block
    · exact h
    simp [guard, h] at same
  have bounds : i + 8 ≤ j := by
    by_cases h : i + 8 ≤ j
    · exact h
    simp [guard, h] at order
  have agree : first = j + 4 ∧ left = n := by
    by_cases h : first = j + 4 ∧ left = n
    · exact h
    simp [guard, h] at matchStart
  obtain ⟨rfl, rfl⟩ := agree
  exact ⟨i,j,left,loc,eq ▸ atId,bounds,params,count,binder,le,pos⟩

private def sampleBlocks (first left : Nat) : Blocks :=
  ⟨fun _ _ => some 0, fun _ _ _ i => some (i+16), fun _ _ _ _ => some (first, left)⟩

-- Block 10, four empty parameter lists, one operation. Only the header
-- is under test here. Reach.launch additionally demands the complete scan.
private def header : Bytes := [10] ++ List.replicate 23 0 ++ [1,0,0,0]
example : blockEntry (sampleBlocks 28 1) header 1 10 = some (28,1) := by decide
example : blockEntry (sampleBlocks 28 1) header 1 11 = none := by decide
example : blockEntry (sampleBlocks 29 1) header 1 10 = none := by decide
example : blockEntry (sampleBlocks 28 0) header 1 10 = none := by decide
example : blockEntry (sampleBlocks 28 1) (header.take 27) 1 10 = none := by decide

#print axioms absent
#print axioms bound
#print axioms frame

end Omega.Synchronization.Compiler.SelfBytes
