import PsiCliCode
import PsiCliSnapshot
import PsiCliFlock
import PsiExitOrigin

namespace Omega.Synchronization.Compiler.CliDispatch
open Hosted Hosted.Link Serial CliCode

-- The selected Linux Build has three owners. Some architectures share
-- a machine, so neither machine number nor a method suffix selects it.
def providers : List (String × String) :=
  (["console.omg::LinuxX86Console",
    "families/posix/filesystem_adapter.omg::FilesystemPosixProvider",
    "process_exit.omg::NativeProcessExit",
    "stderr.omg::LinuxX86ErrorConsole",
    "targets/linux_x86_64/arguments.omg::LinuxX64ArgumentReader",
    "targets/linux_x86_64/filesystem.omg::LinuxX8664PosixFilesystemTarget",
    "targets/linux_x86_64/posix_filesystem.omg::LinuxX8664PosixFilesystem",
    "targets/linux_x86_64/virtual_memory.omg::LinuxX64VirtualMemory",
    "virtual_memory.omg::SystemOsPageExtentProvider"].map (CliProduct.supplier,·)) ++
  [("f785aefc1d047acb36fd51dc78abc5667fb319448d2a34b885039bf7f3c38c96",
    "host_cpu.omg::X86HostCpu"),
   ("dc0bc79003d13f16d1554f84b2f9e8bb5a884016c003d91ccba667fd31414517",
    "project_build/host_target.omg::LinuxX64")]

def approved (c : ServiceWire.Candidate) : Bool :=
  providers.any fun (owner,path) =>
    c.owner == some owner && c.provider == s!"package:{owner}::conformance({path})" &&
    c.declaration == s!"nominal(package-owner(32:{owner}),path({path}))"

def guests (p : Program) := p.candidates.filter approved

-- Compute a witness. Mandatory.launch checks closure independently.
-- There are no computed targets in this grammar.
def active (bs : List Body) : Std.HashSet Nat := Id.run do
  let mut edges : Std.HashMap Nat (List Nat) := {}
  let mut fuel := 1
  for b in bs do
    edges := edges.insert b.id b.calls
    fuel := fuel + b.calls.length
  let mut live : Std.HashSet Nat := {}
  let mut todo := [1]
  for _ in [:fuel] do
    let id :: rest := todo | break
    todo := rest
    if !live.contains id then
      live := live.insert id
      todo := edges.getD id [] ++ todo
  return live

def localRows : Bindings :=
  CliNumeric.rows ++ CliRuns.slots.map (fun s => (2*s.id,12,0)) ++ [(2*164+1,5,0)]

def choose (allowed : List ServiceWire.Candidate) (key : Nat) : Option (Nat × Nat) := do
  let choices := allowed.filter (fun c => c.boundary == key / 2)
  let localRow := localRows.lookup key
  let method := CliSnapshot.methods.lookup (key / 2)
  match choices, localRow, method with
  | [c],none,none =>
    guard ((key % 2 == 1) == (c.boundary == 105))
    return (if key % 2 == 1 then 3 else 2,c.machine)
  | [],some row,none => return row
  | [],none,some f => guard (key % 2 == 0); return (f,0)
  | [],none,none => guard (key % 2 == 0); return (253,0)
  | _,_,_ => none

-- Validate a row independently of the algorithm which proposed it.
-- Keep the selected candidate (including its owner) for a guest edge.
-- For host edges the class and target alone cannot establish identity.
def Licensed (p : Program) (key fact target : Nat) : Prop :=
  (∃ c ∈ p.candidates, approved c = true ∧ c.boundary = key / 2 ∧
    c.machine = target ∧ target ≠ 0 ∧ fact = if key % 2 = 1 then 3 else 2) ∨
  (key,fact,target) = (2*164+1,5,0) ∨
  (key,fact,target) ∈ CliNumeric.rows ∨
  (∃ s ∈ CliRuns.slots, (key,fact,target) = (2*s.id,12,0)) ∨
  (∃ m ∈ CliProduct.slots, (key,fact,target) = (2*m.1,m.2.fact,0)) ∨
  (∃ m ∈ CliProduct.mapped, (key,fact,target) = (2*m.1,4,0))

instance (p key fact target) : Decidable (Licensed p key fact target) := by
  unfold Licensed
  infer_instance

def licensed (p : Program) (t : Bindings) : Bool :=
  t.all fun (key,fact,target) => decide (fact = 253 ∨ Licensed p key fact target)

structure Plan where
  table : Bindings
  live : Std.HashSet Nat

def propose (p : Program) : Option Plan := do
  let bs := p.code.map Control.inventory
  let keys := ((sites bs).eraseDups).mergeSort
  let allowed := guests p
  let full ← keys.mapM fun key => do return (key,← choose allowed key)
  let live := active (bs.map (bind full))
  let used := CliSnapshot.requested p.code live.contains
  let table := full.map fun (key,fact,target) =>
    if (CliSnapshot.methods.lookup (key/2)).isSome && !used.contains (key/2)
    then (key,253,0) else (key,fact,target)
  return ⟨table,live⟩

-- Independent reads of the two complete completion declarations. Check
-- both successor offsets, the actual requirement field, both methods
-- and the first instruction of the selected provider.
def exits (pub : ByteArray) : Option ExitWire.Declarations := do
  let names := CliProduct.Layout.hosted.nameCount
  let .ok (105,a) := ExitWire.publicExit.run ⟨pub,36915146,36915395,names⟩ | none
  let .ok (d,b) := (ExitWire.primitiveExit 1 105).run ⟨pub,36935856,36936106,names⟩ | none
  guard (a.pos = 36915395 ∧ b.pos = 36936106 ∧ d.primitive = 164)
  return d

def checkExit (pub : ByteArray) (ms : List Control.Description) (t : Bindings)
    (links : ExitLinks.Links) : Bool :=
  match exits pub with
  | none => false
  | some d =>
    ExitLinks.check ms t (ExitOrigin.expected ms d) links &&
    decide (ExitOrigin.Matches ⟨pub,1⟩ t ms links d 185)

theorem completion {pub ms t links} (ok : checkExit pub ms t links = true) :
    ∃ d, exits pub = some d ∧ links = ExitOrigin.expected ms d ∧
      ExitOrigin.Matches ⟨pub,1⟩ t ms links d 185 := by
  unfold checkExit at ok
  split at ok
  · contradiction
  · rename_i d found
    obtain ⟨link,origin⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact ⟨d,found,(ExitLinks.exact_links link).1.symm,of_decide_eq_true origin⟩

#print axioms completion
end Omega.Synchronization.Compiler.CliDispatch
