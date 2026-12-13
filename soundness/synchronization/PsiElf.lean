import Init

namespace Omega.Synchronization.X64

namespace Elf

-- ELF64 ET_EXEC, x86-64 little endian, with a single program header.
-- There are no sections, dynamic dependencies or relocations.
def header : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   2, 0, 62, 0, 1, 0, 0, 0,
   0x78, 0, 0x40, 0, 0, 0, 0, 0, -- entry
   64, 0, 0, 0, 0, 0, 0, 0,      -- program header offset
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 64, 0, 56, 0, 1, 0, 0, 0, 0, 0, 0, 0,
   1, 0, 0, 0, 5, 0, 0, 0,       -- PT_LOAD, PF_R | PF_X
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0x40, 0, 0, 0, 0, 0,    -- virtual address
   0, 0, 0x40, 0, 0, 0, 0, 0,    -- physical address
   0, 0x10, 0, 0, 0, 0, 0, 0,    -- file size
   0, 0x10, 0, 0, 0, 0, 0, 0,    -- memory size
   0, 0x10, 0, 0, 0, 0, 0, 0]    -- alignment

theorem header_length : header.length = 120 := rfl

-- Decode the actual fields at the ELF64 offsets independently of the
-- emitter. The size check covers every read, including the alignment field.
def field (bytes : List UInt8) (offset width : Nat) : Nat :=
  ((bytes.drop offset).take width).foldr (fun byte acc => byte.toNat + 256 * acc) 0

def staticRX (image : List UInt8) : Prop :=
  let h := image.take 120
  h.length = 120 ∧ field h 0 8 = 0x00010102464c457f ∧ field h 8 8 = 0 ∧
  field h 16 2 = 2 ∧ field h 18 2 = 62 ∧ field h 20 4 = 1 ∧
  field h 24 8 = 0x400078 ∧ field h 32 8 = 64 ∧ field h 40 8 = 0 ∧
  field h 48 4 = 0 ∧ field h 52 2 = 64 ∧ field h 54 2 = 56 ∧
  field h 56 2 = 1 ∧ field h 58 6 = 0 ∧
  field h 64 4 = 1 ∧ field h 68 4 = 5 ∧ field h 72 8 = 0 ∧
  field h 80 8 = 0x400000 ∧ field h 88 8 = 0x400000 ∧
  field h 96 8 = 4096 ∧ field h 104 8 = 4096 ∧ field h 112 8 = 4096

def entry (image : List UInt8) : Nat := field (image.take 120) 24 8

-- For a staticRX image, map the file bytes of its sole PT_LOAD segment
-- using the encoded virtual address, file size and file offset.
-- This describes byte placement, without assuming an OS or CPU theorem.
def loaded (image : List UInt8) (address : Nat) : Option UInt8 :=
  let h := image.take 120
  let base := field h 80 8
  if base ≤ address ∧ address < base + field h 96 8 then
    image[field h 72 8 + (address - base)]?
  else none

end Elf

def fits (code : List UInt8) : Bool := decide (code.length ≤ 3976)

-- An oversized input yields an invalid page, never a truncated executable.
def link (code : List UInt8) : List UInt8 :=
  if fits code then Elf.header ++ (code ++ List.replicate (3976 - code.length) 0)
  else List.replicate 4096 0

theorem length_link (code : List UInt8) : (link code).length = 4096 := by
  unfold link
  split
  · next h =>
      have bound : code.length ≤ 3976 := of_decide_eq_true h
      rw [List.length_append, Elf.header_length, List.length_append,
          List.length_replicate, Nat.add_sub_of_le bound]
  · exact List.length_replicate

theorem header_link (code : List UInt8) (h : fits code = true) :
    (link code).take 120 = Elf.header := by
  rw [link, ite_eq_left h]
  exact List.take_left' Elf.header_length

theorem layout_link (code : List UInt8) (h : fits code = true) :
    Elf.staticRX (link code) := by
  unfold Elf.staticRX
  rw [header_link code h]
  decide

theorem layout_link_iff (code : List UInt8) :
    Elf.staticRX (link code) ↔ fits code = true := by
  refine ⟨fun valid => ?_, layout_link code⟩
  cases h : fits code with
  | true => rfl
  | false =>
    have magic := valid.2.1
    rw [link, h] at magic
    exact False.elim (Nat.noConfusion (show 0 = 0x00010102464c457f from magic))

theorem fetch_link (code : List UInt8) (h : fits code = true) :
    ((link code).drop 120).take code.length = code := by
  rw [link, ite_eq_left h, ← Elf.header_length, List.drop_left, List.take_left]

theorem padding_link (code : List UInt8) (h : fits code = true) :
    (link code).drop (120 + code.length) = List.replicate (3976 - code.length) 0 := by
  rw [link, ite_eq_left h, ← List.drop_drop, ← Elf.header_length, List.drop_left, List.drop_left]

-- Each code address is past both headers, within the one RX page and
-- below the end of the 64-bit address space.
theorem region_link (code : List UInt8) (h : fits code = true)
    (i : Nat) (hi : i < code.length) :
    0x400000 + 120 ≤ 0x400078 + i ∧ 0x400078 + i < 0x401000 ∧
      0x400078 + i < 2 ^ 64 := by
  have bound : code.length ≤ 3976 := of_decide_eq_true h
  have high : 0x400078 + i < 0x401000 :=
    Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi bound) 0x400078
  exact ⟨Nat.le_add_right 0x400078 i, high, Nat.lt_trans high (by decide)⟩

theorem loaded_byte_link (code : List UInt8) (h : fits code = true)
    (i : Nat) (hi : i < code.length) :
    Elf.loaded (link code) (0x400078 + i) = some code[i] := by
  obtain ⟨lo, high, _⟩ := region_link code h i hi
  have get := congrArg (fun bs : List UInt8 => bs[i]?) (fetch_link code h)
  change (((link code).drop 120).take code.length)[i]? = code[i]? at get
  rw [List.getElem?_take, ite_eq_left hi, List.getElem?_drop, List.getElem?_eq_getElem hi] at get
  have within : 0x400000 ≤ 0x400078 + i ∧ 0x400078 + i < 0x401000 :=
    ⟨Nat.le_trans (Nat.le_add_right _ _) lo, high⟩
  have offset : 0x400078 + i - 0x400000 = 120 + i := by
    rw [show 0x400078 = 0x400000 + 120 from rfl, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [Elf.loaded, header_link code h]
  change (if 0x400000 ≤ 0x400078 + i ∧ 0x400078 + i < 0x401000 then
    (link code)[0 + (0x400078 + i - 0x400000)]? else none) = some code[i]
  rw [ite_eq_left within, Nat.zero_add, offset]
  exact get

theorem entry_byte_link (code : List UInt8) (h : fits code = true)
    (i : Nat) (hi : i < code.length) :
    Elf.loaded (link code) (Elf.entry (link code) + i) = some code[i] := by
  rw [Elf.entry, header_link code h]
  exact loaded_byte_link code h i hi

-- The code length comes from the checked translation. Zero padding alone
-- cannot distinguish a byte string from one with trailing zeroes.
theorem identity_link (a b : List UInt8) (ha : fits a = true) (hb : fits b = true)
    (len : a.length = b.length) (same : link a = link b) : a = b := by
  have eq := fetch_link a ha
  rw [same, len, fetch_link b hb] at eq
  exact eq.symm

#print axioms length_link
#print axioms layout_link
#print axioms layout_link_iff
#print axioms fetch_link
#print axioms padding_link
#print axioms region_link
#print axioms loaded_byte_link
#print axioms entry_byte_link
#print axioms identity_link

end Omega.Synchronization.X64
