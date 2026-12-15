import PsiExitBytes

namespace Omega.Synchronization.Compiler.EntryNames
open ExitWire

-- Machine names are a consistency check. Neither a string nor a
-- declaration's custody authorizes execution or grants a service.
structure Names where
  entry : Nat
  names : List (Nat × String)
  deriving Repr, DecidableEq

-- Offsets and lengths are derived locally. All numbers here count bytes.
structure Frame where
  entry : Nat
  identities : Nat
  publication : Nat
  size : Nat
  metadata : Nat
  deriving Repr

def Frame.start (f : Frame) := f.publication + 8
def Frame.stop (f : Frame) := f.start + f.metadata

private def magic (s : String) : Read Unit := do
  for v in s.toUTF8.data do tag v.toNat
  tag 0

-- codec/codec.rs. Bound reads of the semantic entry by the semantic
-- length. No offset, selected ID or name is supplied by the producer.
def frame : Read Frame := do
  magic "PSIART"; tag 0
  need ((← word16) == 4) "expected published PSIART"
  let body ← word64
  let opt ← word64
  let dbg ← if ← flag then word64 else pure 0
  let size ← word64
  let c ← get
  let publication := c.pos + body + opt + dbg
  need (opt > 0 && size > 8 && publication + size == c.bytes.size) "bad section lengths"
  set {c with limit := c.pos + body}
  magic "PSITERM"
  need ((← word16) == 325 && (← word16) == 143) "unknown PSITERM"
  tag 1; tag 1 -- entry present and selects a machine
  let entry ← word64
  let identities ← count
  need (entry > 0 && identities > 0) "missing semantic entry or identities"
  set {c with pos := publication}
  let metadata ← word64
  need (metadata > 0 && 8 + metadata ≤ size) "invalid publication record length"
  return ⟨entry, identities, publication, size, metadata⟩

-- record-storage/{reader,writer,values}.rs. Canonical unsigned LEB128,
-- restricted to lengths through 65536. Reject redundant high zeroes.
private def length : Read Nat := do
  let a ← byte
  if a < 128 then return a
  let b ← byte
  if b < 128 then
    need (b > 0) "nonminimal sequence length"
    return a % 128 + 128 * b
  let c ← byte
  let n := a % 128 + 128 * (b % 128) + 16384 * c
  need (c > 0 && n ≤ 65536) "unsupported sequence length"
  return n

private def text : Read String := do
  let n ← length
  let c ← get
  skip n
  let some s := String.fromUTF8? (c.bytes.extract c.pos (c.pos + n)) |
    throw "invalid UTF-8"
  need (!s.isEmpty && !s.contains '\x00') "missing text"
  return s

-- publication/machine_provenance.rs. This profile has no embedded
-- source spans. A caller edge is never a substitute for an exact name.
private def machines (entry : Nat) : Read (List (Nat × String)) := do
  let n ← length
  need (0 < n && entry ≤ n) "missing named entry"
  let mut rows := []
  for i in [0:n] do
    let id ← word64
    need (id == i+1) "machine IDs must be consecutive"
    let name ← text
    tag 0 -- no SourceSpan
    rows := (id, name) :: rows
  let mut previous := 0
  for _ in [0:(← length)] do
    let child ← word64
    let parent ← word64
    need (previous < child && child ≤ n && child != entry && parent > 0 &&
      parent ≤ n && parent != child) "invalid caller row"
    previous := child
  return rows.reverse

-- PublishedEntryMetadata has one resolved entry in this Linux profile.
-- Accept package keys and toolchain contracts only. A package key has
-- a canonical 32-byte array encoding with a nonzero digest.
private def declarationId : Read Nat := do
  let id ← word32
  need (0 < id && id < (← get).names) "bad declaration index"
  return id

private def owner : Read (Nat × ByteArray) := do
  let id ← declarationId
  tag 0 -- Ok
  match ← byte with
  | 4 => return (id, ByteArray.empty) -- ToolchainContract
  | 0 => -- Package
    tag 32
    let c ← get
    digest
    let key := c.bytes.extract c.pos (c.pos + 32)
    need (key.data.any (· != 0)) "empty package key"
    return (id, key)
  | _ => throw "unsupported declaration owner"

-- publication/published_entry.rs. Check the complete record, including
-- its ordered calling and source-location tables. No exported data.
def record (entry : Nat) : Read (List (Nat × String)) := do
  let rows ← machines entry
  tag 0 -- no bound applications
  tag 1 -- one entry declaration
  let root ← owner
  tag 0 -- Ok calling custody
  let n ← length
  need (n > 0) "missing calling declarations"
  let mut ids := []
  let mut previous := 0
  for i in [0:n] do
    let d ← owner
    need (previous < d.1 && (i != 0 || d == root)) "calling declaration mismatch"
    previous := d.1
    ids := d.1 :: ids
  need ((← length) == n) "missing calling locations"
  for id in ids.reverse do
    need ((← declarationId) == id) "different location declaration"
    let path ← text
    need (id != root.1 || path == "targets/linux_x86_64/entry.omg") "unsupported entry target"
    need ((← word32) > 0 && (← word32) > 0) "missing line or column"
  return rows

-- Operation evidence is separate from this record. Recognize only its
-- header and the mandatory minimum extent. Rust validates seal contents
-- and canonical forms of the other sections.
private def companion : Read Unit := do
  let c ← get
  if c.pos == c.limit then return
  magic "PSIOEVD"
  need ((← word16) == 1 && (← word16) == 143) "unknown operation evidence"
  digest
  let n ← word32
  let remaining := c.limit - (← get).pos
  need (48*n ≤ remaining && (n == 0) == (remaining == 0)) "truncated operation evidence"

def header? (b : ByteArray) : Option Frame := do
  let .ok (f, _) := frame.run ⟨b,0,b.size,0⟩ | none
  return f

def metadata? (b : ByteArray) (f : Frame) : Option (List (Nat × String) × Nat) := do
  let .ok (rows, end_) := (record f.entry).run ⟨b,f.start,f.stop,f.identities⟩ | none
  let .ok _ := companion.run ⟨b,f.stop,b.size,0⟩ | none
  return (rows,end_.pos)

def Valid (b : ByteArray) (f : Frame) (rows : List (Nat × String)) (pos : Nat) : Prop :=
  f.publication + f.size = b.size ∧ f.start < f.stop ∧ f.stop ≤ b.size ∧ pos = f.stop ∧
  rows.map Prod.fst = List.range' 1 rows.length ∧ f.entry ∈ rows.map Prod.fst

instance (b f rows pos) : Decidable (Valid b f rows pos) := by
  unfold Valid
  infer_instance

def decode? (b : ByteArray) : Option Names := do
  let f ← header? b
  let (rows, pos) ← metadata? b f
  guard (Valid b f rows pos)
  return ⟨f.entry,rows⟩

variable {b : ByteArray} {d : Names} {id : Nat} {x y : String}

-- The selected ID comes from the semantic header, while every name
-- comes from the exact declared extent of the publication metadata.
theorem exact (ok : decode? b = some d) :
    ∃ f pos, header? b = some f ∧ f.entry = d.entry ∧
      metadata? b f = some (d.names, pos) ∧ Valid b f d.names pos := by
  obtain ⟨f, head, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨rows, pos⟩, read, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, valid, same⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj same
  exact ⟨f,pos,head,rfl,read,by simpa [guard, failure] using valid⟩

-- A failed header, missing record, truncation, trailing metadata or a
-- malformed name index cannot fall back to another table.
theorem malformed (bytes : ByteArray) :
    decode? bytes = none ↔ ∀ f rows pos, header? bytes = some f →
      metadata? bytes f = some (rows,pos) → ¬ Valid bytes f rows pos := by
  constructor
  · intro noneRead f rows pos head read valid
    simp [decode?, head, read, guard, valid] at noneRead
  · intro rejected
    cases ok : decode? bytes with
    | none => rfl
    | some d =>
      obtain ⟨f,pos,head,_,read,valid⟩ := exact ok
      exact (rejected f d.names pos head read valid).elim

theorem contiguous (ok : decode? b = some d) :
    d.names.map Prod.fst = List.range' 1 d.names.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ids,_⟩ := exact ok
  exact ids

private theorem indexed {rows : List (Nat × String)} (nd : (rows.map Prod.fst).Nodup)
    (mem : (id,x) ∈ rows) : rows.lookup id = some x := by
  induction rows with
  | nil => contradiction
  | cons row rest ih =>
    obtain ⟨k,v⟩ := row
    have ⟨absent, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with eq | hit
    · cases eq
      simp [List.lookup]
    · have neq : (id == k) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro e
        apply absent
        exact List.mem_map.mpr ⟨(id,x), hit, e⟩
      simpa [List.lookup, neq] using ih tail hit

theorem lookup_iff (ok : decode? b = some d) :
    d.names.lookup id = some x ↔ (id,x) ∈ d.names := by
  constructor
  · intro h
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp h
    simp [eq]
  · exact indexed (by rw [contiguous ok]; exact List.nodup_range')

theorem unique (ok : decode? b = some d)
    (left : (id,x) ∈ d.names) (right : (id,y) ∈ d.names) : x = y :=
  Option.some.inj (((lookup_iff ok).mpr left).symm.trans ((lookup_iff ok).mpr right))

theorem entry_member (ok : decode? b = some d) :
    ∃ name, (d.entry,name) ∈ d.names ∧ d.names.lookup d.entry = some name ∧
      ∀ other, (d.entry,other) ∈ d.names → other = name := by
  obtain ⟨_,_,_,selected,_,_,_,_,_,_,mem⟩ := exact ok
  rw [selected] at mem
  obtain ⟨⟨k,name⟩,hit,eq⟩ := List.mem_map.mp mem
  change k = d.entry at eq
  subst k
  exact ⟨name,hit,(lookup_iff ok).mpr hit, fun _ h => unique ok h hit⟩

#print axioms exact
#print axioms malformed
#print axioms contiguous
#print axioms lookup_iff
#print axioms unique
#print axioms entry_member

end Omega.Synchronization.Compiler.EntryNames
