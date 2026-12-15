import PsiConstructionAdmission

namespace Omega.Synchronization.Compiler.Construction.Adapter

-- The reviewed Build has four literal bindings and exactly one target.
-- Regenerate the complete bytes, including providers and closed imports.
structure Numbers where
  read : Nat
  write : Nat
  deriving DecidableEq, Repr

def linux : Numbers := ⟨0,1⟩

def Numbers.entries (n : Numbers) : List (String × Nat) :=
  [("read",n.read), ("write",n.write), ("read_slice",n.read), ("write_slice",n.write)]

private def binding (b : String × Nat) : String :=
  "    Build::bind_native::<|console|::LinuxX86ConsoleIo::" ++ b.1 ++
  ">(builder, linux_x86_64, |native|::ForeignBinding::Syscall { number: " ++ toString b.2 ++ " });\n"

def Numbers.provider (n : Numbers) : ByteArray :=
  ("use {omega}/language/core/process/external_binding.omg as native;\n" ++
   "use {omega}/language/core/process/process_exit.omg as process;\n" ++
   "use {omega}/language/core/memory/unsafe.omg as trust;\n" ++
   "use console.omg;\nuse process_exit.omg;\n\nmachine build(builder: @mutable BuildPlan) {\n" ++
   "    builder.product = BuildProduct::Package { name: \"system\" };\n" ++
   "    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(builder);\n" ++
   "    Build::select_provider::<|console|::Console, |console|::LinuxX86Console>(builder, linux_x86_64);\n" ++
   String.join (n.entries.map binding) ++
   "    Build::select_provider::<|process|::ProcessExit, |process_exit|::NativeProcessExit>" ++
   "(builder, linux_x86_64);\n}\n").toUTF8

-- This is a restricted decision on one Rust match expression, whose
-- enclosing file is independently pinned by the mandatory source review.
private def header := "pub const fn descriptor_system_call("
private def footer := "\n#[cfg(test)]\nmod tests {"

def Numbers.selector (n : Numbers) : String :=
  "\n    target: TargetProfile,\n    number: i64,\n) -> Option<(DescriptorAbi, DescriptorOperation)> {\n" ++
  "    let operation = match (target, number) {\n" ++
  "        (TargetProfile::LinuxX64, " ++ toString n.read ++
  ") | (TargetProfile::LinuxArm64, 63) => DescriptorOperation::Read,\n" ++
  "        (TargetProfile::LinuxX64, " ++ toString n.write ++
  ") | (TargetProfile::LinuxArm64, 64) => {\n            DescriptorOperation::Write\n        }\n" ++
  "        _ => return None,\n    };\n    Some((DescriptorAbi::LinuxKernel, operation))\n}\n"

def fragment (bytes : ByteArray) : Option String := do
  let text ← String.fromUTF8? bytes
  let [_,body] := text.splitOn header | none
  let [expr,_] := body.splitOn footer | none
  return expr

inductive Op where
  | read | write
  deriving DecidableEq, Repr

def Numbers.operation (n : Numbers) (number : Int) : Option Op :=
  if number = n.read then some .read else if number = n.write then some .write else none

-- Compare each side against the reviewed target independently. Just
-- composing two producer-controlled tables would allow a double swap.
def check (build rust : ByteArray) : Bool :=
  decide (build = linux.provider ∧ fragment rust = some linux.selector)

variable {build rust : ByteArray}

theorem exact (ok : check build rust = true) :
    build = linux.provider ∧ fragment rust = some linux.selector ∧
    (∀ k : Int, linux.operation k = some .read ↔ k = 0) ∧
    (∀ k : Int, linux.operation k = some .write ↔ k = 1) ∧
    (∀ k : Int, linux.operation k = none ↔ k ≠ 0 ∧ k ≠ 1) := by
  obtain ⟨a,b⟩ := of_decide_eq_true ok
  refine ⟨a,b,?_,?_,?_⟩ <;> intro k <;>
    by_cases zero : k = 0 <;> by_cases one : k = 1 <;> simp_all [linux,Numbers.operation]

def Selects (build rust : ByteArray) (slot : Nat) : Prop :=
  ∃ n : Numbers, build = n.provider ∧ fragment rust = some n.selector ∧
    ∃ method number, ServiceWire.methods[slot-1]? = some method ∧
      (method,number) ∈ n.entries ∧
      ((slot = 10 ∧ method = "read" ∧ number = 0 ∧ n.operation number = some .read) ∨
       (slot = 11 ∧ method = "write" ∧ number = 1 ∧ n.operation number = some .write))

theorem selects (ok : check build rust = true) {slot : Nat} (role : slot = 10 ∨ slot = 11) :
    Selects build rust slot := by
  obtain ⟨provider,selector,_⟩ := exact ok
  refine ⟨linux,provider,selector,?_⟩
  rcases role with rfl | rfl
  · exact ⟨"read",0,by decide⟩
  · exact ⟨"write",1,by decide⟩

open Hosted Hosted.Link Serial Mandatory

-- The contract remaining with the host is to resolve the literal
-- binding to this adapter and implement its read or write faithfully.
theorem pending {p : Project} {q : Request} {bs : List Body} {offers : Offers} {catalog : List Nat}
    {table : Bindings} {capture : Option Installation} {live : Nat → Bool}
    {c : CertifiedPsi q bs offers catalog table capture live}
    {source : ByteArray} {ms : List Control.Description} {vm : List Vm.Lowered}
    {published installed : ExitLinks.Links} {env : Environment} {s : Cursor.Config}
    (adapter : check build rust = true) (src : RustCursor.check source = true)
    (control : Control.check c ms vm = true)
    (services : ServiceAdmission.check p.build q offers table ms published installed live = true)
    (profile : Construction.check p q.bytes ms = true)
    (bodies : SiteWire.check (some .console) q.bytes ms = true)
    (path : RustCursor.Reach source c env (Control.link table ms) s)
    (waiting : s.mode = .outside) :
    ∃ before id, RustCursor.Reach source c env (Control.link table ms) before ∧
      before.mode = .running ∧ s = { before with pc := before.pc.next, mode := .outside } ∧
      RustCursor.DescriptorAt .console c.val.bytes table before.pc id ∧
      Endpoint c.val.bytes before.pc id ∧ Selects build rust id := by
  obtain ⟨_,_,_,_,_,_,origin,_⟩ := deadlock_free src control services profile bodies path
  obtain ⟨_,_,before,id,prior,mode,_,after,role,slot,endpoint⟩ := origin waiting
  exact ⟨before,id,prior,mode,after,slot,endpoint,selects adapter role⟩

#print axioms exact
#print axioms selects
#print axioms pending
end Omega.Synchronization.Compiler.Construction.Adapter
