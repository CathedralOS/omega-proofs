import PsiCliAdmission
import PsiSerialDispatch

namespace Omega.Synchronization.Compiler.CliServices
open CliBuild (Service)

-- Only the Linux x86-64 syscall leaves in this profile. A number alone
-- cannot distinguish the argument cursor, a stream and a reused file.
structure Method where
  owner : String
  name : String
  number : Nat
  grants : List Service
  fact : Nat
  deriving DecidableEq, Repr

def fs (name : String) : Service := ("fsauth",name)
def readGrant := fs "FilesystemContentRead"
def writeGrant := fs "FilesystemContentWrite"
def queryGrant := fs "FilesystemMetadataQuery"
def metadataGrant := fs "FilesystemMetadataMutation"
def namespaceGrant := fs "FilesystemNamespaceMutation"
def directoryGrant := fs "DirectoryEnumeration"

def file (name : String) (n : Nat) (grants : List Service) : Method :=
  ⟨"PosixFilesystemLinux",name,n,grants,4⟩

def view (name : String) (n : Nat) (grant : Service) : Method :=
  ⟨"PosixFilesystemLinuxX86ByteViews",name,n,[grant],4⟩

def flock := file "flock" 73 []

-- Keep the SDK's binding order and all the permissions of multi-grant
-- calls. A descriptor operation such as flock has no declared grant.
def files : List Method := [
  file "openat" 257 [readGrant,writeGrant,metadataGrant,namespaceGrant],
  view "read" 0 readGrant, view "write" 1 writeGrant,
  view "pread64" 17 readGrant, view "pwrite64" 18 writeGrant,
  file "close" 3 [], file "lseek" 8 [],
  file "mkdirat" 258 [metadataGrant,namespaceGrant], file "unlinkat" 263 [namespaceGrant],
  file "fchmodat" 268 [metadataGrant], file "fchmod" 91 [metadataGrant],
  file "renameat" 264 [namespaceGrant], file "linkat" 265 [namespaceGrant],
  file "symlinkat" 266 [namespaceGrant], view "readlinkat" 267 queryGrant,
  view "getdents64" 217 directoryGrant, file "newfstatat" 262 [queryGrant],
  file "fstat" 5 [queryGrant], file "ftruncate" 77 [writeGrant,metadataGrant],
  file "utimensat" 280 [metadataGrant], file "fsync" 74 [], file "fdatasync" 75 [],
  file "dup" 32 [], flock, file "fchownat" 260 [metadataGrant], file "fchown" 93 [metadataGrant]]

def argument (name : String) (n : Nat) : Method :=
  ⟨"LinuxX64CommandLineIo",name,n,
    if name == "close" then [] else [("process_authority","ProcessArguments")],11⟩

def page (name : String) (n : Nat) : Method :=
  ⟨"LinuxX64VirtualMemoryIo",name,n,[("vm","OsPageMemory")],11⟩

def stderr : Method := ⟨"LinuxX86ErrorIo","write",1,[("process_authority","StandardError")],4⟩

def catalog : List Method :=
  [argument "openat" 257,argument "read" 0,argument "close" 3,stderr,
   page "mmap" 9,page "munmap" 11] ++ files

def key (m : Method) := (m.owner,m.name)

-- This compares a source inventory, never an executable or a grant.
def review (src : CliBuild.Inputs) (target : String) (methods : List Method) : Bool :=
  CliBuild.check src && target == "linux_x86_64" && decide (methods = catalog)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
private theorem inventory :
    (catalog.map key).Nodup ∧ (files.map Method.number).Nodup ∧
    (∀ s ∈ CliBuild.unavailable, s ∈ catalog.flatMap Method.grants) ∧
    (∀ m ∈ catalog, ∀ s ∈ m.grants, s ∈ CliBuild.unavailable) ∧
    (∀ m ∈ catalog, m.fact = 4 ∨ m.fact = 11) := by
  decide

theorem coverage {src target methods} (ok : review src target methods = true) :
    src = CliBuild.expected ∧ target = "linux_x86_64" ∧ methods = catalog ∧
    (methods.map key).Nodup ∧ (files.map Method.number).Nodup ∧
    ∀ s, s ∈ methods.flatMap Method.grants ↔ s ∈ CliBuild.unavailable := by
  simp [review, CliBuild.check] at ok
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := ok
  obtain ⟨ids,numbers,all,only,_⟩ := inventory
  refine ⟨rfl,rfl,rfl,ids,numbers,fun s => ⟨?_,all s⟩⟩
  intro h
  obtain ⟨m,mem,g⟩ := List.mem_flatMap.mp h
  exact only m mem s g

-- The kernel holds a flock on an open file description. Duplicate file
-- descriptors can denote the same description. Model all possible sets
-- of other holders, including descriptions owned by this same worker.
structure Holder where
  description : Nat
  exclusive : Bool

inductive Result where
  | acquired | released | wouldBlock | waiting | error
  deriving DecidableEq

def conflict (holders : List Holder) (description : Nat) (exclusive : Bool) : Bool :=
  holders.any fun h => h.description != description && (h.exclusive || exclusive)

def lockResult (holders : List Holder) (description flags : Nat) : Result :=
  if flags = 8 then .released
  else if flags ∈ [1,2,5,6] then
    if conflict holders description (flags == 2 || flags == 6) then
      if flags ≥ 4 then .wouldBlock else .waiting
    else .acquired
  else .error

def permitted (flags : Nat) := flags == 5 || flags == 6 || flags == 8

theorem nonwaiting {flags} (ok : permitted flags = true) (holders : List Holder) (d : Nat) :
    lockResult holders d flags ≠ .waiting := by
  simp [permitted] at ok
  rcases ok with (rfl|rfl)|rfl <;> simp [lockResult] <;> split <;> decide

-- Package recovery requests LOCK_EX | LOCK_NB. An actual conflict is a
-- caller-visible WouldBlock. It cannot manufacture ownership.
theorem recovery (holders : List Holder) (d : Nat) :
    (lockResult holders d 6 = .acquired ↔ ∀ h ∈ holders, h.description = d) ∧
    (lockResult holders d 6 = .wouldBlock ↔ ∃ h ∈ holders, h.description ≠ d) := by
  simp [lockResult,conflict,List.any_eq_true]

structure Call where
  method : Method
  -- A statically resolved argument for flock, absent for all other calls.
  flags : Option Nat

def allowed (c : Call) : Bool :=
  decide (c.method ∈ catalog) &&
    if c.method.number == 73 then c.flags.any permitted else c.flags.isNone

def contract (cs : List Call) : Bool := !cs.isEmpty && cs.all allowed

-- The executable validator must separately establish the exact site,
-- descriptor class, flags and selected bindings on every dispatch.
theorem flags_bound {cs c} (ok : contract cs = true) (mem : c ∈ cs)
    (lock : c.method.number = 73) :
    c.method = flock ∧ ∃ flags, c.flags = some flags ∧
      ∀ holders d, lockResult holders d flags ≠ .waiting := by
  simp only [contract, Bool.and_eq_true, List.all_eq_true] at ok
  have h := ok.2 c mem
  simp [allowed,lock] at h
  have only : ∀ m ∈ catalog, m.number = 73 → m = flock := by decide
  refine ⟨only _ h.1 lock, ?_⟩
  cases eq : c.flags with
  | none => simp [eq] at h
  | some f =>
    have valid : permitted f = true := by simpa [eq] using h.2
    exact ⟨f,rfl,nonwaiting valid⟩

def rows (cs : List Call) : List Serial.Row := cs.map fun c => (38,c.method.fact)

theorem accepted {cs} (ok : contract cs = true) :
    Serial.accepts (cs.map fun _ => 38) (rows cs) = true := by
  simp [contract] at ok
  refine Serial.exact_rows.mpr ⟨by simp [ok.1], by simp [rows,Function.comp_def], ?_⟩
  intro r mem
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  have h := ok.2 c hc
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases inventory.2.2.2.2 _ h.1 with eq | eq <;> simp [eq,Serial.decode]

theorem all_runs {cs} (ok : contract cs = true) (env : Serial.Environment) {s}
    (path : Serial.Reachable env (rows cs) s) : s ≠ .internal ∧ s ≠ .reentered :=
  Serial.serial_safe (accepted ok) env path

example : contract [⟨flock, some 6⟩,⟨flock, some 8⟩] = true := by decide
example : contract [⟨flock, none⟩] = false := by decide
example : contract [⟨flock, some 2⟩] = false := by decide
example : lockResult [⟨9,true⟩] 7 2 = .waiting := by decide
example : lockResult [⟨9,true⟩] 7 6 = .wouldBlock := by decide
example : contract [⟨{stderr with fact := 11}, none⟩] = false := by decide

#print axioms coverage
#print axioms nonwaiting
#print axioms recovery
#print axioms flags_bound
#print axioms accepted
#print axioms all_runs
end Omega.Synchronization.Compiler.CliServices
