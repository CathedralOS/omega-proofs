import Init

namespace Omega.Synchronization.Compiler.SourceDigest

/- Unkeyed BLAKE3, first 32 root bytes. Only the low half of a compression
   result is needed, both for chaining values and for this digest size.
   Fixed-width words avoid allocating lists in the compression loop. -/

private structure CV where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

private structure Block where
  x0 : UInt32
  x1 : UInt32
  x2 : UInt32
  x3 : UInt32
  x4 : UInt32
  x5 : UInt32
  x6 : UInt32
  x7 : UInt32
  x8 : UInt32
  x9 : UInt32
  x10 : UInt32
  x11 : UInt32
  x12 : UInt32
  x13 : UInt32
  x14 : UInt32
  x15 : UInt32

private structure Quad where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

private def iv : CV :=
  ⟨0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19⟩

@[inline] private def ror (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

private def mix (a b c d x y : UInt32) : Quad :=
  let a := a + b + x
  let d := ror (d ^^^ a) 16
  let c := c + d
  let b := ror (b ^^^ c) 12
  let a := a + b + y
  let d := ror (d ^^^ a) 8
  let c := c + d
  let b := ror (b ^^^ c) 7
  ⟨a, b, c, d⟩

private def round (v m : Block) : Block :=
  let p := mix v.x0 v.x4 v.x8 v.x12 m.x0 m.x1
  let q := mix v.x1 v.x5 v.x9 v.x13 m.x2 m.x3
  let r := mix v.x2 v.x6 v.x10 v.x14 m.x4 m.x5
  let s := mix v.x3 v.x7 v.x11 v.x15 m.x6 m.x7
  let a := mix p.a q.b r.c s.d m.x8 m.x9
  let b := mix q.a r.b s.c p.d m.x10 m.x11
  let c := mix r.a s.b p.c q.d m.x12 m.x13
  let d := mix s.a p.b q.c r.d m.x14 m.x15
  ⟨a.a, b.a, c.a, d.a, d.b, a.b, b.b, c.b, c.c, d.c, a.c, b.c, b.d, c.d, d.d, a.d⟩

private def permute (m : Block) : Block :=
  ⟨m.x2, m.x6, m.x3, m.x10, m.x7, m.x0, m.x4, m.x13,
   m.x1, m.x11, m.x12, m.x5, m.x9, m.x14, m.x15, m.x8⟩

private def compress (cv : CV) (m : Block) (counter : Nat) (len flags : UInt32) : CV :=
  let v := round ⟨cv.a, cv.b, cv.c, cv.d, cv.e, cv.f, cv.g, cv.h, iv.a, iv.b, iv.c, iv.d,
    counter.toUInt32, (counter >>> 32).toUInt32, len, flags⟩ m
  let m := permute m
  let v := round v m
  let m := permute m
  let v := round v m
  let m := permute m
  let v := round v m
  let m := permute m
  let v := round v m
  let m := permute m
  let v := round v m
  let v := round v (permute m)
  ⟨v.x0 ^^^ v.x8, v.x1 ^^^ v.x9, v.x2 ^^^ v.x10, v.x3 ^^^ v.x11,
   v.x4 ^^^ v.x12, v.x5 ^^^ v.x13, v.x6 ^^^ v.x14, v.x7 ^^^ v.x15⟩

@[inline] private def byte (src : ByteArray) (i : Nat) : UInt32 :=
  if h : i < src.size then src[i].toUInt32 else 0

private def word (src : ByteArray) (i : Nat) : UInt32 :=
  byte src i ||| (byte src (i+1) <<< 8) ||| (byte src (i+2) <<< 16) ||| (byte src (i+3) <<< 24)

private def block (src : ByteArray) (i : Nat) : Block :=
  ⟨word src i, word src (i+4), word src (i+8), word src (i+12),
   word src (i+16), word src (i+20), word src (i+24), word src (i+28),
   word src (i+32), word src (i+36), word src (i+40), word src (i+44),
   word src (i+48), word src (i+52), word src (i+56), word src (i+60)⟩

private def chunkStart : UInt32 := 1
private def chunkEnd : UInt32 := 2
private def parent : UInt32 := 4
private def root : UInt32 := 8

-- A final full block still carries CHUNK_END. Empty input hashes one
-- zero-padded block with length zero and both chunk flags.
private def chunk (src : ByteArray) (index : Nat) (rootFlag : UInt32)
    (cv : CV) (offset remaining : Nat) (startFlag : UInt32) : CV :=
  if remaining ≤ 64 then
    compress cv (block src offset) index remaining.toUInt32 (startFlag ||| chunkEnd ||| rootFlag)
  else
    let next := compress cv (block src offset) index 64 startFlag
    chunk src index rootFlag next (offset + 64) (remaining - 64) 0
termination_by remaining
decreasing_by omega

-- The left subtree is the largest power of two strictly less than the
-- chunk count. Only the last compression of the whole tree uses ROOT.
private def tree (src : ByteArray) (index count : Nat) (rootFlag : UInt32) : CV :=
  if count ≤ 1 then
    let offset := index * 1024
    chunk src index rootFlag iv offset (min 1024 (src.size - offset)) chunkStart
  else
    let split := 2 ^ (count - 1).log2
    let l := tree src index split 0
    let r := tree src (index + split) (count - split) 0
    compress iv ⟨l.a, l.b, l.c, l.d, l.e, l.f, l.g, l.h,
                 r.a, r.b, r.c, r.d, r.e, r.f, r.g, r.h⟩ 0 64 (parent ||| rootFlag)
termination_by count
decreasing_by
  · have := Nat.log2_self_le (n := count - 1) (by omega)
    omega
  · have := Nat.pow_pos (a := 2) (n := (count - 1).log2) (by decide)
    omega

private def appendLE (bs : ByteArray) (x : UInt32) : ByteArray :=
  (((bs.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

private def encode (v : CV) : ByteArray :=
  let a := appendLE ByteArray.empty v.a
  let b := appendLE a v.b
  let c := appendLE b v.c
  let d := appendLE c v.d
  let e := appendLE d v.e
  let f := appendLE e v.f
  let g := appendLE f v.g
  appendLE g v.h

def digest (src : ByteArray) : ByteArray :=
  encode (tree src 0 ((src.size + 1023) / 1024) root)

theorem digest_size (src : ByteArray) : (digest src).size = 32 := by
  simp only [digest, encode, appendLE, ByteArray.size_push, ByteArray.size_empty]

#print axioms digest
#print axioms digest_size

end Omega.Synchronization.Compiler.SourceDigest
