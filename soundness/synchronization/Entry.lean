namespace Omega.Synchronization.Entry

-- Zero denotes a local check independent of a selected replay.
def psiAppend (count saved incoming : Nat) : Bool :=
  count == 0 || saved == incoming

def nativeAppend (bound : Bool) (saved incoming : Nat) : Bool :=
  !bound || saved == incoming

def psiStart (saved entry slot : Nat) : Bool :=
  saved == 0 || (saved == entry && decide (slot > 0))

def nativeStart (saved entry emitted : Nat) : Bool :=
  saved == 0 || (saved == entry && decide (entry < 4096) && emitted == 1)

-- A trace records checked roots, newest first, since the last reset.
-- Only successful appends contribute a body. A failed product is discarded.
inductive Built (accept : List Nat → Nat → Nat → Bool) : List Nat → Nat → Prop
  | empty : Built accept [] 0
  | append {roots saved incoming} : Built accept roots saved →
      accept roots saved incoming = true → Built accept (incoming :: roots) incoming

def psi (roots : List Nat) := psiAppend roots.length
def native (roots : List Nat) := nativeAppend (!roots.isEmpty)

theorem same_append : psi = native := by
  funext roots saved incoming
  cases roots <;> simp [psi, native, psiAppend, nativeAppend]

theorem uniform {roots saved} (h : Built psi roots saved) :
    ∀ r ∈ roots, r = saved := by
  induction h with
  | empty => simp
  | @append roots saved incoming _ ok ih =>
    intro r hr
    rcases List.mem_cons.mp hr with eq | prev
    · exact eq
    · have ne : roots ≠ [] := by intro e; simp [e] at prev
      have eq : saved = incoming := by simpa [psi, psiAppend, ne] using ok
      exact (ih r prev).trans eq

theorem psi_entry {roots saved entry slot r} (h : Built psi roots saved)
    (active : r ∈ roots) (nz : r ≠ 0) (ok : psiStart saved entry slot = true) :
    entry = r ∧ slot > 0 := by
  have eq := uniform h r active
  subst saved
  simp [psiStart, nz] at ok
  exact ⟨ok.1.symm, ok.2⟩

theorem native_entry {roots saved entry emitted r} (h : Built native roots saved)
    (active : r ∈ roots) (nz : r ≠ 0) (ok : nativeStart saved entry emitted = true) :
    entry = r ∧ entry < 4096 ∧ emitted = 1 := by
  rw [← same_append] at h
  have eq := uniform h r active
  subst saved
  simp [nativeStart, nz] at ok
  exact ⟨ok.1.1.symm, ok.1.2, ok.2⟩

-- The Wasm assembly also uses the count-based append guard. An implicit
-- first function must not substitute for the replay's marked entry.
def wasmStart (saved index imports count selected declared : Nat) (marked : Bool) : Bool :=
  if saved == 0 then true else if index < imports then false else
    let slot := index - imports
    decide (slot < 64) && decide (slot < count) && marked && saved == selected && saved == declared

theorem wasm_entry {roots saved index imports count selected declared marked r}
    (h : Built psi roots saved) (active : r ∈ roots) (nz : r ≠ 0)
    (ok : wasmStart saved index imports count selected declared marked = true) :
    imports ≤ index ∧ index - imports < 64 ∧ index - imports < count ∧
    marked = true ∧ selected = r ∧ declared = r := by
  have eq := uniform h r active
  subst saved
  have live : imports ≤ index := by
    apply Nat.le_of_not_lt
    intro lt
    simp [wasmStart, nz, lt] at ok
  simp [wasmStart, nz, Nat.not_lt_of_ge live] at ok
  exact ⟨live, ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, ok.1.2.symm, ok.2.symm⟩

end Omega.Synchronization.Entry

#print axioms Omega.Synchronization.Entry.same_append
#print axioms Omega.Synchronization.Entry.uniform
#print axioms Omega.Synchronization.Entry.psi_entry
#print axioms Omega.Synchronization.Entry.native_entry
#print axioms Omega.Synchronization.Entry.wasm_entry
