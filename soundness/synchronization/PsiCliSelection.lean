import PsiCliCode

namespace Omega.Synchronization.Compiler.CliSelection
open ServiceWire (Selection Candidate)
open Hosted.Link (Bindings)

-- The three packages in this Build have eleven Linux service bindings.
-- Keep the schema distinct from the selecting conformance. The two
-- toolchain schemas have a package-owned implementation.
private def service (owner schema path : String) : Selection :=
  let tool := !schema.contains "::"
  let surface := if tool then "toolchain::" ++ schema else "package:" ++ owner ++ "::" ++ schema
  let name := if tool then "nominal(toolchain-owner,path(" ++ schema ++ "))"
              else CliWire.nominal owner schema
  ⟨"linux_x86_64",surface,ServiceWire.traitName name,CliWire.nominal owner path,
    "package:" ++ owner ++ "::conformance(" ++ path ++ ")",none,owner,owner⟩

def expected : List Selection :=
  let sdk := service CliProduct.supplier
  [sdk "OsPageExtentProvider" "virtual_memory.omg::SystemOsPageExtentProvider",
   sdk "ProcessExit" "process_exit.omg::NativeProcessExit",
   sdk "arguments.omg::ProcessArgumentReader" "targets/linux_x86_64/arguments.omg::LinuxX64ArgumentReader",
   sdk "console.omg::Console" "console.omg::LinuxX86Console",
   sdk "families/posix/filesystem_host.omg::PosixFilesystemHost"
     "targets/linux_x86_64/posix_filesystem.omg::LinuxX8664PosixFilesystem",
   sdk "families/posix/filesystem_host.omg::PosixFilesystemTarget"
     "targets/linux_x86_64/filesystem.omg::LinuxX8664PosixFilesystemTarget",
   sdk "filesystem.omg::Filesystem" "families/posix/filesystem_adapter.omg::FilesystemPosixProvider",
   sdk "stderr.omg::ErrorConsole" "stderr.omg::LinuxX86ErrorConsole",
   sdk "virtual_memory.omg::VirtualMemoryHost" "targets/linux_x86_64/virtual_memory.omg::LinuxX64VirtualMemory",
   service "f785aefc1d047acb36fd51dc78abc5667fb319448d2a34b885039bf7f3c38c96"
     "host_cpu.omg::HostCpu" "host_cpu.omg::X86HostCpu",
   service "dc0bc79003d13f16d1554f84b2f9e8bb5a884016c003d91ccba667fd31414517"
     "project_build/host_target.omg::HostTarget" "project_build/host_target.omg::LinuxX64"]

-- The end is the first byte of the independently read behavior table.
-- Only the authenticated hosted image has these offsets.
def read (pub : ByteArray) : Option (List Selection) := do
  let spans ← CliProduct.names? .hosted pub
  let .ok (rows,c) := (SiteWire.selectionRows spans).run ⟨pub,37902651,37909545,spans.size⟩ | none
  guard (c.pos = 37909545 ∧ rows.length = 68)
  return rows

def linux (ss : List Selection) := ss.filter (·.target == "linux_x86_64")

def belongs (s : Selection) (c : Candidate) : Bool :=
  decide (c.owner = some s.owner ∧ s.owner = s.custodian ∧ s.specialization = none ∧
    s.provider = c.provider ∧ s.declaration = c.declaration ∧
    s.application = c.application ∧ s.application = c.receiving)

def candidates (ss : List Selection) (cs : List Candidate) :=
  cs.filter fun c => (linux ss).any (belongs · c)

-- Require one supplying selection for each chosen application, including
-- the 35 candidates which have no synchronization row in this executable.
def valid (ss : List Selection) (cs : List Candidate) : Bool :=
  let active := linux ss
  let selected := candidates ss cs
  decide (active = expected) &&
  cs.all (fun c => ss.any (belongs · c)) &&
  active.all (fun s => selected.any (belongs s)) &&
  selected.all (fun c => (active.filter (belongs · c)).length == 1) &&
  decide (selected.length = 117 ∧ (selected.map (·.boundary)).Nodup)

def atKey (cs : List Candidate) (k : Nat) : List (Nat × Nat) :=
  (cs.filter (·.boundary == k / 2)).map fun c => (if k % 2 = 1 then 3 else 2,c.machine)

-- Remove every guest resolution. Retain the ordered keys and all
-- non-guest grants. A zero pair has no execution meaning.
def localPlan (t : Bindings) : Bindings :=
  t.map fun (k,f,m) => if f == 2 || f == 3 then (k,0,0) else (k,f,m)

def restore (cs : List Candidate) (base : Bindings) : Bindings :=
  base.map fun (k,f,m) => match atKey cs k with
    | [pair] => (k,pair)
    | _ => (k,f,m)

def agrees (cs : List Candidate) (t : Bindings) : Bool :=
  t.all (fun (k,f,m) => decide (atKey cs k = if f = 2 ∨ f = 3 then [(f,m)] else [])) &&
    decide (restore cs (localPlan t) = t)

def check (pub : ByteArray) (cs : List Candidate) (t : Bindings) : Bool :=
  match read pub with
  | none => false
  | some ss => valid ss cs && agrees (candidates ss cs) t

variable {pub : ByteArray} {cs : List Candidate} {t u : Bindings}

theorem exact (ok : check pub cs t = true) :
    ∃ ss, read pub = some ss ∧ linux ss = expected ∧
      (candidates ss cs).length = 117 ∧ ((candidates ss cs).map (·.boundary)).Nodup ∧
      restore (candidates ss cs) (localPlan t) = t ∧
      ∀ k f m, (k,f,m) ∈ t →
        atKey (candidates ss cs) k = if f = 2 ∨ f = 3 then [(f,m)] else [] := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i ss found
    simp only [valid,agrees,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    exact ⟨ss,found,ok.1.1.1.1.1,ok.1.2.1,ok.1.2.2,ok.2.2,
      fun k f m mem => ok.2.1 (k,f,m) mem⟩

theorem unique (x : check pub cs t = true) (y : check pub cs u = true)
    (same : localPlan t = localPlan u) : t = u := by
  obtain ⟨_,r,_,_,_,a,_⟩ := exact x
  obtain ⟨_,r',_,_,_,b,_⟩ := exact y
  cases Option.some.inj (r.symm.trans r')
  rw [same] at a
  exact a.symm.trans b

theorem origin (ok : check pub cs t = true) {k f m} (row : (k,f,m) ∈ t)
    (guest : f = 2 ∨ f = 3) :
    ∃ ss, read pub = some ss ∧ ∃ s ∈ ss, s.target = "linux_x86_64" ∧ s ∈ expected ∧
      ∃ c ∈ cs, c.boundary = k / 2 ∧ c.machine = m ∧ f = (if k % 2 = 1 then 3 else 2) ∧
        c.owner = some s.owner ∧ s.owner = s.custodian ∧ s.specialization = none ∧
        s.provider = c.provider ∧ s.declaration = c.declaration ∧
        s.application = c.application ∧ s.application = c.receiving := by
  obtain ⟨ss,r,policy,_,_,_,atSlot⟩ := exact ok
  have member : (f,m) ∈ atKey (candidates ss cs) k := by
    simp [atSlot k f m row,guest]
  obtain ⟨c,hit,pair⟩ := List.mem_map.mp member
  obtain ⟨chosen,boundary⟩ := List.mem_filter.mp hit
  obtain ⟨offer,found⟩ := List.mem_filter.mp chosen
  obtain ⟨s,selected,matchRow⟩ := List.any_eq_true.mp found
  have h := List.mem_filter.mp selected
  simp only [Prod.mk.injEq] at pair
  exact ⟨ss,r,s,h.1,eq_of_beq h.2,policy ▸ selected,c,offer,eq_of_beq boundary,pair.2,
    pair.1.symm,of_decide_eq_true matchRow⟩

#print axioms exact
#print axioms unique
#print axioms origin
end Omega.Synchronization.Compiler.CliSelection
