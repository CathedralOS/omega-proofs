import PsiArgumentInstallation
import PsiPageLedger

namespace Omega.Synchronization.Compiler.PageInstallation
open ArgumentInstallation (Inputs Stamp source stamp once)
open PageLedger

-- The same SDK Build and Rust installer have already been pinned for
-- arguments and diagnostics. These are the additional page inputs.
def reviewed : List Stamp := [
  ("source/application/read_file.omg",
    7306,0x5329fe197934c54bff6289a1cdeee1eaceedde7db5138bca90c7b5f000a8f574),
  ("source/library/system/virtual_memory.omg",
    3309,0xeb8815438938bb7afca9e58612f42031267c3aa8e81c36d44eeedf663e21eba8),
  ("source/library/system/targets/linux_x86_64/virtual_memory.omg",
    1913,0x6f662e0256d7888d89aab840e38e74596cc2203739949a27bd457a3692b27bd1),
  ("source/library/system/families/linux/virtual_memory.omg",
    5936,0xc96a592b9cd486d0481731def3c00c732c05cac9fdc45ebd95b5be429127b8eb),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/storage/virtual_memory.rs",
    14891,0x7dddc5e35cd4ace9da339ddd874170322a8e233b0ff025e621bf7f6ac93f096e),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/storage/allocation/allocation.rs",
    32599,0x73602436bdbcd0472cb6d6a146bacfb1ef4e08caf3c416c67e7c2f392a9edc15),
  ("source-rust/subsystems/interpreter/host/src/execution/host_imports/storage/allocation/backing.rs",
    5766,0x89ad56aa568008d648f37912835eb4726f4dc0bd944c1953c6cce2656a34ed1d),
  ("source-rust/subsystems/interpreter/memory/providers/backing.rs",
    5529,0x950e89393bf3b219cf1554fe6372001db61b4eb109e820a01b35e6dd3ae318b1),
  ("source-rust/subsystems/compiler/build/model/accounting/invocation.rs",
    17741,0x2b9f707a5b5468743d942a9bccbbe93ae3aa870d6caa5245aea20ca7171fbde3)]

structure Numbers where
  mmap : Nat
  munmap : Nat

def linux : Numbers := ⟨9,11⟩

def Numbers.bindings (n : Numbers) : String :=
  let bind := fun name id => "    Build::bind_native::<|linux_x86_64_virtual_memory_impl|::LinuxX64VirtualMemoryIo::" ++
    name ++ ">(\n        builder,\n        linux_x86_64,\n" ++
    "        |native|::ForeignBinding::Syscall { number: " ++ toString (id : Nat) ++ " }\n    );\n"
  "    Build::select_provider::<|vm|::VirtualMemoryHost, |linux_x86_64_virtual_memory_impl|::LinuxX64VirtualMemory>(builder, linux_x86_64);\n" ++
    bind "mmap" n.mmap ++ bind "munmap" n.munmap

def Numbers.selector (n : Numbers) : String :=
  let arm := fun (id : Nat) (other op : String) =>
    "            (TargetProfile::LinuxX64, " ++ toString id ++ ") | (TargetProfile::LinuxArm64, " ++ other ++
    ") => {\n                Some(VirtualMemoryOperation::" ++ op ++ ")\n            }\n"
  arm n.mmap "222" "LinuxMmap" ++ arm n.munmap "215" "LinuxMunmap"

def install := r#"                bind_reviewed!(
                    synchronous,
                    virtual_memory::VirtualMemoryImport::admit(
                        program,
                        declaration,
                        binding,
                        std::sync::Arc::clone(allocations),
                    )
                );"#

def bind := r#"                        if let Some(adapter) = $admission? {
                            instance.bind_import(*slot, adapter)?;
                            installed.$class.push(*slot);
                            continue;
                        }"#

-- Include the rollback and release paths as well as the happy path.
def reserve := r#"        let shared = self
            .sponsor
            .account
            .consumed
            .lock()
            .map_err(|_| EvaluationAccountingError::AccountUnavailable)?;
        let local = self
            .consumed
            .lock()
            .map_err(|_| EvaluationAccountingError::AccountUnavailable)?;
        Ok((shared, local))"#

def refund := r#"        let mut shared = self
            .account
            .sponsor
            .account
            .consumed
            .lock()
            .unwrap_or_else(|error| error.into_inner());
        let mut local = self
            .account
            .consumed
            .lock()
            .unwrap_or_else(|error| error.into_inner());"#

def allocation := r#"            Some(account) => match account.reserve_storage(1, length) {
                Ok(lease) => Some(lease),
                Err(_) => return Ok(0),
            },
            None => None,
        };
        let mut bytes = Vec::new();
        if self.allocations.try_reserve(1).is_err() || bytes.try_reserve_exact(capacity).is_err() {
            return Ok(0);
        }"#

def release := r#"        allocation.backing.retire()?;
        if let Some(charge) = &mut allocation.charge {
            charge.shrink(0, allocation.length)"#

-- Explicit source checks help localize a failed review. Their presence
-- alone neither proves Rust semantics nor grants a host import.
def structural (shared extra : Inputs) : Bool := Id.run do
  let some sdk := source shared 3 | return false
  let some installer := source shared 7 | return false
  let some file := source extra 0 | return false
  let some api := source extra 1 | return false
  let some target := source extra 2 | return false
  let some family := source extra 3 | return false
  let some adapter := source extra 4 | return false
  let some ledger := source extra 5 | return false
  let some resolver := source extra 6 | return false
  let some backing := source extra 7 | return false
  let some accounting := source extra 8 | return false
  return once file "|vm|::VirtualMemoryHost::try_allocate(size)" &&
    once file "|vm|::VirtualMemoryHost::deallocate(move retired)" &&
    once api "public boundary trait OsPageMemory {}" &&
    once target "|linux_vm|::try_allocate::<LinuxX64VirtualMemorySyscalls>(byte_count)" &&
    once target "|linux_vm|::deallocate::<LinuxX64VirtualMemorySyscalls>(storage)" &&
    (family.splitOn "Io::mmap(0u64, aligned, 3u64, 34u64, -1i64, 0u64)").length == 3 &&
    once family "Io::munmap(base, length)" && once sdk linux.bindings &&
    once installer bind && once installer install &&
    once installer r#"    let storage = std::rc::Rc::new(allocation::AllocationStorage {
        values: std::sync::Arc::clone(allocations),
    });
    instance.bind_storage_resolver(storage.clone())?;
    let mut installed = InstalledAdapters {
        storage,"# &&
    once adapter linux.selector &&
    once adapter "validate_signature(&signature, declaration, binding, operation)?;" &&
    once adapter "admit_exact_foreign_call(signature, declaration, binding, &native_signature)" &&
    once adapter "let base = values.allocate(len, 1, call.boundary.get())?;\n                let val = if base == 0 { -12 } else { i128::from(base) };" &&
    once adapter "addr != 0 || prot != 3 || flags != 34 || fd != -1 || offset != 0 || len == 0" &&
    once adapter "let mut values = self\n            .values\n            .lock()" &&
    once adapter "VirtualMemoryOperation::LinuxMunmap => {\n                let (addr, _len) = (u64_arg(0)?, u64_arg(1)?);\n                values.release(addr)?;" &&
    once ledger allocation &&
    once ledger release && once resolver "let values = self\n            .values\n            .lock()" &&
    once resolver "allocation.backing.byte_count()?" &&
    once backing "Ok(std::mem::take(&mut state.bytes))" &&
    once accounting reserve && once accounting refund &&
    once accounting "self.account.release_storage(self.cells, self.payload_bytes);" &&
    once accounting "self.account.release_storage(cells, payload_bytes);"

def check (cli : CliBuild.Inputs) (shared extra : Inputs) : Bool :=
  ArgumentInstallation.check cli shared && structural shared extra &&
    decide (extra.map stamp = reviewed)

theorem exact {cli shared extra} (ok : check cli shared extra = true) :
    ArgumentInstallation.check cli shared = true ∧ structural shared extra = true ∧
    extra.map stamp = reviewed ∧ ("vm","OsPageMemory") ∈ CliBuild.reaches ∧
    ("vm","OsPageMemory") ∈ CliBuild.requests := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨valid,_⟩ := ArgumentInstallation.exact ok.1.1
  obtain ⟨_,_,_,_,_,_,subset,_⟩ := CliBuild.exact valid
  have used : ("vm","OsPageMemory") ∈ CliBuild.reaches := by decide
  exact ⟨ok.1.1,ok.1.2,ok.2,used,subset _ used⟩

theorem changed {cli shared extra other} (ok : check cli shared extra = true)
    (edit : extra.map stamp ≠ other.map stamp) : check cli shared other = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact edit ((exact ok).2.2.1.trans (exact accepted).2.2.1.symm)

-- Classify only the selected Linux x86-64 adapter, never arbitrary
-- synchronous host facts, intrinsic byte-run calls or native mappings.
def select (accepted : Bool)
    (target : String) (syscall : Nat) : Option Operation :=
  if target == "linux_x86_64" && accepted then
    if syscall = linux.mmap then some .allocate
    else if syscall = linux.munmap then some .release
    else none
  else none

def operation (cli : CliBuild.Inputs) (shared extra : Inputs) :=
  select (check cli shared extra)

theorem dispatch {cli shared extra target id op}
    (ok : operation cli shared extra target id = some op) :
    check cli shared extra = true ∧ target = "linux_x86_64" ∧
    ((id = 9 ∧ op = .allocate) ∨ (id = 11 ∧ op = .release)) ∧
    ∀ k s, Workers.Reaches (fun _ => program [⟨k,op⟩]) (s : Workers.State 1) →
      ∀ env rejected, Serial.targets env (Serial.decode (38,11)) (outcome s rejected) := by
  simp only [operation, select, linux, Bool.and_eq_true, beq_iff_eq] at ok
  split at ok
  · next h =>
      refine ⟨h.2,h.1,?_,fun _ _ runs env rejected => PageLedger.dispatch env runs rejected⟩
      by_cases first : id = 9
      · subst id
        simp at ok
        exact .inl ⟨rfl,ok.symm⟩
      · by_cases second : id = 11
        · subst id
          simp at ok
          exact .inr ⟨rfl,ok.symm⟩
        · simp [first,second] at ok
  · contradiction

#print axioms exact
#print axioms changed
#print axioms dispatch

end Omega.Synchronization.Compiler.PageInstallation
