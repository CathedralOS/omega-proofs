import PsiCliServices

namespace Omega.Synchronization.Compiler.CliPlan
open CliServices

-- A product request does not grant a dispatch to the entry. The two
-- extra services have source bindings but no permissible entry site.
def input : CliBuild.Service := ("process_authority","StandardInput")
def time : CliBuild.Service := ("time_host","TimeHost")
def output : CliBuild.Service := ("process_authority","StandardOutput")
def exitGrant : CliBuild.Service := ("process_exit","ProcessExit")

def streams : List Method := [
  ⟨"LinuxX86ConsoleIo","write",1,[output],4⟩,
  ⟨"LinuxX86ConsoleIo","write_slice",1,[output],4⟩,
  {stderr with name := "write_slice"}]

def unused : List Method := [
  ⟨"LinuxX86ConsoleIo","read",0,[input],4⟩,
  ⟨"LinuxX86ConsoleIo","read_slice",0,[input],4⟩,
  -- No admitted serial effect for a clock read. Poll is a separate
  -- finite timer adapter. Neither operation is granted to this entry.
  ⟨"LinuxX64TimeRead","clock_gettime",228,[time],252⟩,
  ⟨"LinuxX64TimeRead","poll",7,[time],8⟩]

inductive Leaf where
  | syscall (method : Method)
  | processExit
  deriving DecidableEq

def Leaf.grants : Leaf → List CliBuild.Service
  | .syscall m => m.grants
  | .processExit => [exitGrant]

def Leaf.fact : Leaf → Nat
  | .syscall m => m.fact
  | .processExit => 5

def entry := (catalog ++ streams).map Leaf.syscall ++ [Leaf.processExit]
def requested := entry ++ unused.map Leaf.syscall

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem service_partition :
    (∀ s ∈ CliBuild.requests, s ∈ requested.flatMap Leaf.grants) ∧
    (∀ s ∈ requested.flatMap Leaf.grants, s ∈ CliBuild.requests) ∧
    (∀ s ∈ CliBuild.reaches, s ∈ entry.flatMap Leaf.grants) ∧
    (∀ s ∈ entry.flatMap Leaf.grants, s ∈ CliBuild.reaches) ∧
    CliBuild.requests.filter (fun s => decide (s ∉ CliBuild.reaches)) = [input,time] ∧
    (∀ m ∈ unused, Leaf.syscall m ∉ entry) ∧
    ((catalog ++ streams ++ unused).map key).Nodup := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide

structure Binding where
  id : Nat
  leaf : Leaf
  deriving DecidableEq

structure Site where
  binding : Binding
  flags : Option Nat
  stream : Option Nat
  tag : Nat
  fact : Nat
  exit : Bool

def streamFd : Leaf → Option Nat
  | .processExit => none
  | .syscall m =>
    if m.owner == "LinuxX86ConsoleIo" then some 1
    else if m.owner == "LinuxX86ErrorIo" then some 2 else none

def permittedSite (table : List Binding) (s : Site) : Bool :=
  decide (s.binding ∈ table) && s.tag == 38 && s.fact == s.binding.leaf.fact &&
    s.stream == streamFd s.binding.leaf &&
    match s.binding.leaf with
    | .processExit => s.exit && s.flags.isNone
    | .syscall m => !s.exit && (allowed ⟨m,s.flags⟩ || (decide (m ∈ streams) && s.flags.isNone))

-- These inputs must be recovered from the executable and live dispatch
-- table independently. Equality of syscall numbers is not evidence of
-- equal providers. For example, all three read adapters use syscall 0.
def check (src : CliBuild.Inputs) (target : String) (methods : List Method)
    (published installed : List Binding) (sites : List Site) : Bool :=
  review src target methods && decide (installed = published) &&
  decide ((installed.map Binding.id).Nodup) &&
  installed.all (fun b => b.id != 0 && decide (b.leaf ∈ entry)) &&
  !sites.isEmpty && sites.all (permittedSite installed)

theorem exact {src target methods published installed sites}
    (ok : check src target methods published installed sites = true) :
    src = CliBuild.expected ∧ target = "linux_x86_64" ∧ methods = catalog ∧
    installed = published ∧ (installed.map Binding.id).Nodup ∧
    (∀ b ∈ installed, b.id ≠ 0 ∧ b.leaf ∈ entry ∧ ∀ s ∈ b.leaf.grants, s ∈ CliBuild.reaches) ∧
    sites ≠ [] ∧ ∀ s ∈ sites, s.binding ∈ installed ∧ s.tag = 38 ∧
      s.fact = s.binding.leaf.fact ∧ s.stream = streamFd s.binding.leaf ∧
      (s.exit = true ↔ s.binding.leaf = .processExit) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨rev,tables⟩,ids⟩,slots⟩,nonempty⟩,uses⟩ := ok
  obtain ⟨a,b,c,_⟩ := coverage rev
  refine ⟨a,b,c,tables,ids,?_,by simpa using nonempty,?_⟩
  · intro x hx
    obtain ⟨nz,mem⟩ := slots x hx
    refine ⟨by simpa using nz,mem,fun s h => ?_⟩
    exact service_partition.2.2.2.1 s (List.mem_flatMap.mpr ⟨x.leaf,mem,h⟩)
  · intro x hx
    have h := uses x hx
    simp only [permittedSite,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    refine ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,?_⟩
    cases e : x.binding.leaf <;> simp [e] at h ⊢ <;> exact h.2.1

theorem lock_flags {src target methods published installed sites s}
    (ok : check src target methods published installed sites = true)
    (site : s ∈ sites) (lock : s.binding.leaf = .syscall flock) :
    ∃ flags, s.flags = some flags ∧ ∀ holders d, lockResult holders d flags ≠ .waiting := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  have h := ok.2 s site
  have reject : flock ∉ streams := by decide
  simp [permittedSite,lock,reject] at h
  exact (flags_bound (cs := [⟨flock,s.flags⟩]) (c := ⟨flock,s.flags⟩)
    (by simp [contract,h.2.2]) (by simp) rfl).2

def siteRows (sites : List Site) : List Serial.Row := sites.map fun s => (s.tag,s.fact)

theorem all_runs {src target methods published installed sites}
    (ok : check src target methods published installed sites = true)
    (env : Serial.Environment) {state} (path : Serial.Reachable env (siteRows sites) state) :
    state ≠ .internal ∧ state ≠ .reentered := by
  obtain ⟨_,_,_,_,_,slots,ne,uses⟩ := exact ok
  refine Serial.serial_safe (xs := sites.map Site.tag) ?_ env path
  refine Serial.exact_rows.mpr ⟨by simp [ne], by simp [siteRows,Function.comp_def], ?_⟩
  intro r hr
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hit,tag,fact,_⟩ := uses s mem
  rw [tag,fact]
  have safe : ∀ l ∈ entry, Serial.decode (38,l.fact) ≠ .unknown := by decide
  exact safe _ (slots _ hit).2.1

#print axioms service_partition
#print axioms exact
#print axioms lock_flags
#print axioms all_runs
end Omega.Synchronization.Compiler.CliPlan
