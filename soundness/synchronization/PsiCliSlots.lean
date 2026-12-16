import PsiCliPlan
import PsiCliProvider
import PsiStorageProvider

namespace Omega.Synchronization.Compiler.CliSlots
open CliServices
open Hosted.Link (Bindings)

-- Interpret a slot number only in the scope of the reviewed provider
-- program. Each underlying checker also binds the package, declarations,
-- graph, installation and inactive slots. Never infer a name from a fact.
inductive Profile where
  | cli (kind : CliWire.Kind)
  | storage (kind : StorageWire.Kind)
  deriving DecidableEq

def slots : Profile → List (Nat × Method)
  | .cli .arguments => [(6,argument "openat" 257),(7,argument "close" 3),(9,argument "read" 0)]
  | .cli .stderr => [(5,stderr)]
  | .storage .metadata => [(125,file "newfstatat" 262 [queryGrant])]
  | .storage .buffer => [(15,page "mmap" 9),(16,page "munmap" 11)]

def profileTable : Profile → Bindings
  | .cli k => CliProvider.policy k
  | .storage k => StorageProvider.policy k

def actions : Profile → List (Nat × Cursor.Action)
  | .cli k => CliProvider.actions k
  | .storage k => StorageProvider.actions k

-- Retain the original completion bit, fact and target while comparing.
-- Other rows are covered by the complete policy comparison. Class 12
-- is local sealed storage and must never become an external service.
def external (table : Bindings) : Bindings :=
  table.filter fun (_,fact,_) => fact != 2 && fact != 253 && fact != 12

def project (p : Profile) : Bindings :=
  (slots p).map fun (id,m) => (2*id,m.fact,0)

def audit (p : Profile) (table : Bindings) : Bool :=
  decide (table = profileTable p) && decide (external table = project p) &&
  (slots p).all (fun (_,m) => allowed ⟨m,none⟩)

private theorem supported (p : Profile) : audit p (profileTable p) = true := by
  cases p with
  | cli k => cases k <;> decide
  | storage k => cases k <;> decide

theorem cli {k b target q offers table live installation ms record}
    (h : CliProvider.check k b target q offers table live installation ms record = true) :
    audit (.cli k) table = true := by
  rw [(CliProvider.exact h).1.2.2.2.1]
  exact supported (.cli k)

theorem storage {k b target q offers table live installation ms record}
    (h : StorageProvider.check k b target q offers table live installation ms record = true) :
    audit (.storage k) table = true := by
  rw [(StorageProvider.exact h).1.2.2.2.1]
  exact supported (.storage k)

private theorem classify (p : Profile) {id fact : Nat}
    (h : (id,Cursor.Action.row (38,fact)) ∈ actions p) :
    (p = .storage .buffer ∧ id ∈ [5,6,7,8] ∧ fact = 12) ∨
      ∃ m, (id,m) ∈ slots p ∧ fact = m.fact := by
  cases p with
  | cli k =>
    cases k <;> simp [actions,CliProvider.actions] at h
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inr ⟨argument "openat" 257,by simp [slots],rfl⟩
      · exact .inr ⟨argument "close" 3,by simp [slots],rfl⟩
      · exact .inr ⟨argument "read" 0,by simp [slots],rfl⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact .inr ⟨stderr,by simp [slots],rfl⟩
  | storage k =>
    cases k <;> simp [actions,StorageProvider.actions] at h
    · obtain ⟨rfl,rfl⟩ := h
      exact .inr ⟨file "newfstatat" 262 [queryGrant],by simp [slots],rfl⟩
    · rcases h with h | h | h | h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl ⟨rfl,by simp [h.1],h.2⟩
      · exact .inl ⟨rfl,by simp [h.1],h.2⟩
      · exact .inl ⟨rfl,by simp [h.1],h.2⟩
      · exact .inl ⟨rfl,by simp [h.1],h.2⟩
      · exact .inr ⟨page "mmap" 9,by simp [slots],rfl⟩
      · exact .inr ⟨page "munmap" 11,by simp [slots],rfl⟩

-- Compose with the action membership supplied at every live AND saved
-- program counter by both provider all_runs theorems.
theorem at_site {p table id fact} (ok : audit p table = true)
    (h : (id,Cursor.Action.row (38,fact)) ∈ actions p) :
    (p = .storage .buffer ∧ id ∈ [5,6,7,8] ∧ fact = 12) ∨
    ∃ m, (id,m) ∈ slots p ∧ (2*id,fact,0) ∈ external table ∧
      m ∈ catalog ∧ fact = m.fact ∧ m.number ≠ 73 := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  rcases classify p h with localRun | ⟨m,mem,rfl⟩
  · exact .inl localRun
  have valid := ok.2 _ mem
  change allowed ⟨m,none⟩ = true at valid
  simp [allowed] at valid
  refine .inr ⟨m,mem,?_,valid.1,rfl,by simpa using valid.2⟩
  rw [ok.1.2]
  exact List.mem_map.mpr ⟨_,mem,rfl⟩

#print axioms cli
#print axioms storage
#print axioms at_site
end Omega.Synchronization.Compiler.CliSlots
