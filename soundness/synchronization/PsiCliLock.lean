import PsiCliBinding
import PsiReceiver

namespace Omega.Synchronization.Compiler.CliLock
open ExitWire

-- The receiver first recovers and approves this lock with the ordinary
-- package manager. Project only one Linux Product installation. Do not
-- search the free-form review or source text for binding declarations.
inductive Locator where
  | syscall (number : Nat)
  | elf (object symbol version : String)
  deriving DecidableEq

structure Native where
  requirement : String
  schema : String
  supplier : String
  locator : Locator
  deriving DecidableEq

private def takeBytes (n : Nat) : Read ByteArray := do
  let c ← get
  skip n
  return c.bytes.extract c.pos (c.pos+n)

private def text (b : ByteArray) : Read String := do
  let some s := String.fromUTF8? b | throw "invalid UTF-8"
  return s

private def line : Read String := do
  let c ← get
  for i in [c.pos:min c.limit (c.pos+4096)] do
    if c.bytes[i]? == some 10 then
      let value ← text (← takeBytes (i-c.pos))
      tag 10
      return value
  throw "unterminated lock line"

private def expect (s : String) : Read Unit := do
  need ((← line) == s) s!"expected {s}"

private def number (field : String) : Read Nat := do
  let [name,raw] := (← line).splitOn " " | throw "bad count"
  let some n := raw.toNat? | throw "missing count"
  need (name == field && toString n == raw && n ≤ (← get).limit) "wrong size field"
  return n

-- record-storage uses little-endian variable-length string sizes. Limit
-- them to three canonical groups in this profile and stay in the record.
private def sized : Read ByteArray := do
  let mut n := 0
  for i in [0:3] do
    let b ← byte
    n := n + (b % 128) * 128^i
    if b < 128 then
      need (b != 0) "empty or noncanonical field"
      return ← takeBytes n
  throw "oversize record field"

private def stamp : Read String := do
  let b ← sized
  need (b.size == 32 && b.data.any (· != 0)) "invalid commitment"
  return ServiceWire.keyHex b

private def readNative (first : Bool) : Read Native := do
  let requirement ← text (← sized)
  let schema ← stamp
  need ((← sized) == "linux_x86_64".toUTF8) "wrong locator target"
  let locator ← match ← byte with
    | 1 => do pure (Locator.syscall (← word64))
    | 0 => do
      -- ELF imports are framed, never turned into Linux syscall grants.
      tag 2
      pure (Locator.elf (← text (← sized)) (← text (← sized)) (← text (← sized)))
    | _ => throw "unsupported native locator"
  discard (text (← sized)) -- producer spelling, covered by the approved lock
  let supplier ← stamp
  discard stamp -- occurrence digest
  need ((← word64) == 1 && (← flag) == first) "unexpected evaluation reference"
  if first then
    -- One shared evaluation in this SDK. Its usage fields and observation
    -- are opaque to this projection and remain subject to host recovery.
    discard stamp
    need ((← takeBytes 4) == "BER3".toUTF8) "unexpected evaluation version"
    skip 182
    discard stamp
    need ((← word64) == 2 && (← flag)) "unexpected preparation reference"
    tag 0
  return ⟨requirement,schema,supplier,locator⟩

private def nativeRows : Read (List Native) := do
  let n ← byte
  need (n > 0 && n < 128) "unsupported binding count"
  let mut rows := []
  for i in [0:n] do rows := (← readNative (i == 0)) :: rows
  need ((← get).pos == (← get).limit) "unconsumed native record"
  return rows.reverse

private def unhex (s : String) : Option ByteArray := do
  let mut hi := 16
  let mut out := ByteArray.empty
  for b in s.toUTF8.data do
    let n := b.toNat
    let d ← if 48 ≤ n && n ≤ 57 then some (n-48)
      else if 97 ≤ n && n ≤ 102 then some (n-87) else none
    if hi == 16 then hi := d
    else
      out := out.push (16*hi+d).toUInt8
      hi := 16
  guard (hi == 16)
  return out

private def platform := "omega.target-profile.v1:linux_x86_64"

private def product (block : String) : Read (List Native) := do
  let compiler :: pkg :: purpose :: target :: execution :: rest := block.splitOn "\n"
    | throw "short compilation"
  need (compiler.startsWith "compiler " && pkg.startsWith "package " && purpose == "purpose product" &&
    target == "target " ++ platform && execution == "execution " ++ platform) "wrong compilation"
  let "" :: "end_compilation" :: rows := rest.reverse | throw "incomplete compilation"
  let records := rows.filter (·.startsWith "native_bindings_v1 ")
  if records.isEmpty then return []
  let [record] := records | throw "duplicate native records"
  need (rows.head? == some record) "misplaced native record"
  let some bytes := unhex (record.drop "native_bindings_v1 ".length).toString |
    throw "invalid binding encoding"
  match nativeRows.run' ⟨bytes,0,bytes.size,0⟩ with
  | .error e => throw e
  | .ok entries =>
    need (entries.all fun r => pkg == "package " ++ r.supplier) "supplier is not the product package"
    return entries

def read : Read (List Native) := do
  expect "omega_lock 4"
  expect "targets 1"
  expect ("target " ++ platform)
  let source ← text (← takeBytes (← number "source"))
  need (source.startsWith ("omega-source-closure 8\ntarget \"" ++ platform ++
    "\"\nroot\nrole application\n")) "not a Linux application lock"
  let count ← number "occurrences"
  let mut all := []
  for i in [0:count] do
    let [label,index,purpose,target,execution] := (← line).splitOn " " | throw "bad occurrence"
    need (label == "occurrence" && index == toString i && target == platform &&
      execution == platform) "unexpected occurrence"
    skip (← number "acceptance")
    let compilation ← takeBytes (← number "compilation")
    if purpose == "product" then
      all := all ++ (← product (← text compilation))
    else
      need (purpose == "build") "unsupported occurrence purpose"
  skip (← number "decisions")
  expect "end_target"
  expect "end"
  need ((← get).pos == (← get).limit && !all.isEmpty) "missing or trailing lock records"
  need (decide ((all.map Native.requirement).Nodup)) "ambiguous requirement"
  return all

def decode (bytes : ByteArray) : Option (List Native) :=
  (read.run' ⟨bytes,0,bytes.size,0⟩).toOption

open CliServices (Method)
open CliWire (Requirement)
open Hosted.Link (Bindings)

-- A full callable in the executable must also occur verbatim in the
-- approved package. Resolve the adapter separately, including its module.
def modulePath : String → Option String
  | "LinuxX86ConsoleIo" => some "console.omg"
  | "LinuxX86ErrorIo" => some "stderr.omg"
  | "LinuxX64CommandLineIo" => some "targets/linux_x86_64/arguments.omg"
  | "LinuxX64VirtualMemoryIo" => some "targets/linux_x86_64/virtual_memory.omg"
  | "PosixFilesystemLinux" | "PosixFilesystemLinuxX86ByteViews" =>
    some "targets/linux_x86_64/posix_filesystem_native.omg"
  | _ => none

def adapterFor (owner : String) (m : Method) (name : String) : Bool :=
  match modulePath m.owner with
  | none => false
  | some path =>
    let symbol := CliWire.nominal owner (path ++ "::" ++ m.owner ++ "::" ++ m.name)
    name.startsWith (ServiceWire.callHead symbol)

def adapter := adapterFor CliWire.systemKey

def BindsFor (owner : String) (r : Native) (req : Requirement) (m : Method) : Prop :=
  r.requirement = req.1 ∧ r.schema = req.2 ∧ r.supplier = owner ∧
  r.locator = .syscall m.number ∧ adapterFor owner m req.1 = true ∧
  m ∈ CliServices.catalog ++ CliPlan.streams

instance (owner r req m) : Decidable (BindsFor owner r req m) := by unfold BindsFor; infer_instance

abbrev Binds := BindsFor CliWire.systemKey

theorem reject_elf {owner : String} {r req m object symbol version}
    (elf : Native.locator r = .elf object symbol version) : ¬ BindsFor owner r req m := by
  intro ok
  have eq := ok.2.2.2.1
  rw [elf] at eq
  contradiction

abbrev Slot := Nat × Method

def bindsFor (owner : String) (rows : List Native) (reqs : List Requirement) (s : Slot) : Bool :=
  match reqs[s.1-1]? with
  | none => false
  | some req =>
    match rows.filter (·.requirement == req.1) with
    | [r] => s.1 != 0 && decide (BindsFor owner r req s.2)
    | _ => false

abbrev binds := bindsFor CliWire.systemKey

theorem resolved {owner rows reqs s} (ok : bindsFor owner rows reqs s = true) :
    s.1 ≠ 0 ∧ ∃ req r, reqs[s.1-1]? = some req ∧ r ∈ rows ∧ BindsFor owner r req s.2 ∧
      rows.filter (·.requirement == req.1) = [r] := by
  unfold bindsFor at ok
  split at ok
  · contradiction
  rename_i req eq
  split at ok
  · rename_i r one
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ok
    have mem : r ∈ rows.filter (·.requirement == req.1) := by rw [one]; simp
    exact ⟨ok.1,req,r,eq,(List.mem_filter.mp mem).1,ok.2,one⟩
  · contradiction

def image (p : CliSlots.Profile) (bytes : ByteArray) : Option CliWire.Image :=
  match p with
  | .cli k => CliWire.decode? k bytes
  | .storage k => StorageWire.decode? k bytes

-- This is an additional conjunct of the provider review. The paired
-- installation, pinned lock and exact executable all use the same bytes.
def check (p : CliSlots.Profile) (pub : ByteArray) (code : List Control.Description)
    (table : Bindings) (direct saved : Receiver.Snapshot) (lock approved receipt : ByteArray) : Bool :=
  Receiver.check direct saved lock approved receipt &&
  decide (direct.image = pub) && CliSlots.audit p table &&
  match decode lock, image p pub with
  | some rows, some wire =>
    decide (wire.code = code) && (CliSlots.slots p).all (binds rows wire.requirements)
  | _,_ => false

theorem exact {p pub code table direct saved lock approved receipt}
    (ok : check p pub code table direct saved lock approved receipt = true) :
    direct = saved ∧ saved.image = pub ∧ approved = SourceDigest.digest lock ∧
    receipt = saved.identity ++ approved ∧ table = CliSlots.profileTable p ∧
    CliSlots.external table = CliSlots.project p ∧
    ∃ rows wire, decode lock = some rows ∧ image p pub = some wire ∧ wire.code = code ∧
      ∀ s ∈ CliSlots.slots p, s.1 ≠ 0 ∧
        ∃ req r, wire.requirements[s.1-1]? = some req ∧ r ∈ rows ∧ Binds r req s.2 ∧
          rows.filter (·.requirement == req.1) = [r] := by
  simp only [check, CliSlots.audit, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨verified,same⟩,⟨⟨policy,slots⟩,_⟩⟩,rest⟩ := ok
  obtain ⟨eq,_,_,pin,stamp⟩ := Receiver.exact verified
  refine ⟨eq,eq ▸ same,pin,stamp,policy,slots,?_⟩
  split at rest
  · rename_i rows wire h k
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at rest
    exact ⟨rows,wire,h,k,rest.1,fun _ hs => resolved (rest.2 _ hs)⟩
  · contradiction

-- Apply at every current or suspended PC using CliProvider.all_runs or
-- StorageProvider.all_runs. The local storage operations have no host row.
theorem at_site {p pub code table direct saved lock approved receipt id fact}
    (ok : check p pub code table direct saved lock approved receipt = true)
    (site : (id,Cursor.Action.row (38,fact)) ∈ CliSlots.actions p) :
    (p = .storage .buffer ∧ id ∈ [5,6,7,8] ∧ fact = 12) ∨
    ∃ m rows wire req r, (id,m) ∈ CliSlots.slots p ∧
      (2*id,fact,0) ∈ CliSlots.external table ∧ m.fact = fact ∧ m.number ≠ 73 ∧
      decode lock = some rows ∧ image p saved.image = some wire ∧
      wire.requirements[id-1]? = some req ∧ r ∈ rows ∧ Binds r req m ∧
      rows.filter (·.requirement == req.1) = [r] := by
  obtain ⟨_,same,_,_,_,_,rows,wire,parsed,readWire,_,each⟩ := exact ok
  have audit := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).2
  rcases CliSlots.at_site audit site with localRun | ⟨m,mem,slot,_,eq,nw⟩
  · exact .inl localRun
  obtain ⟨_,req,r,found,installed,binding,unique⟩ := each (id,m) mem
  exact .inr ⟨m,rows,wire,req,r,mem,slot,eq.symm,nw,parsed,same.symm ▸ readWire,
    found,installed,binding,unique⟩

#print axioms at_site
#print axioms reject_elf
#print axioms resolved
#print axioms exact
end Omega.Synchronization.Compiler.CliLock
