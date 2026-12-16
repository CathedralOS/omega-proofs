import PsiSerialDispatch

namespace Omega.Synchronization.Compiler.CliStorage

-- The tree probe pops the last path segment, including a final lookup
-- for the empty path. Neither branch may ignore the opaque identity.
abbrev Key := Nat × List Nat

def probe (keys : List Key) (owner : Nat) : List Nat → Bool
  | [] => decide ((owner,[]) ∈ keys)
  | x :: xs => decide ((owner,(x :: xs).reverse) ∈ keys) || probe keys owner xs

def scan (keys : List Key) (owner : Nat) (path : List Nat) : Bool :=
  keys.any fun k => k.1 == owner && decide (k.2 <+: path)

def overlap (keys : List Key) (owner : Nat) (path : List Nat) : Bool :=
  if keys.length ≤ path.length then scan keys owner path else probe keys owner path.reverse

private theorem probe_exact (keys : List Key) (o : Nat) (xs : List Nat) :
    probe keys o xs = true ↔ ∃ p, (o,p) ∈ keys ∧ ∃ rest, p ++ rest = xs.reverse := by
  induction xs with
  | nil => simp [probe]
  | cons x xs ih =>
    simp only [probe, Bool.or_eq_true, decide_eq_true_eq, ih, List.reverse_cons]
    constructor
    · rintro (hit|⟨p,mem,q,e⟩)
      · exact ⟨_,hit,[],by simp⟩
      · exact ⟨_,mem,q ++ [x],by simp [← List.append_assoc,e]⟩
    · rintro ⟨p,mem,q,eq⟩
      have rev := congrArg List.reverse eq
      simp only [List.reverse_append, List.reverse_reverse, List.reverse_singleton] at rev
      cases h : q.reverse with
      | nil =>
        have empty : q = [] := by simpa using h
        simp [empty] at eq
        exact .inl (eq ▸ mem)
      | cons y ys =>
        rw [h] at rev
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at rev
        exact .inr ⟨_,mem,ys.reverse,by simpa using congrArg List.reverse rev.2⟩

theorem prefix_exact (keys : List Key) (owner : Nat) (path : List Nat) :
    overlap keys owner path = scan keys owner path := by
  unfold overlap
  split
  · rfl
  apply Bool.eq_iff_iff.mpr
  rw [probe_exact, List.reverse_reverse]
  simp only [scan, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨p,m,r⟩
    exact ⟨(owner,p),m,rfl,r⟩
  · rintro ⟨⟨o,p⟩,m,eq,h⟩
    simp only at eq
    subst o
    exact ⟨p,m,h⟩

-- A resident hint is conservative. It never supplies the authority to
-- perform an atomic transfer, even after taking or appending rows.
structure Storage where
  cells : List Serial.Slot
  hint : Bool

def Sound (s : Storage) := Serial.Slot.resident ∈ s.cells → s.hint = true

def possible (s : Storage) := s.hint && !s.cells.isEmpty

def take (s : Storage) : Storage × Storage := (⟨[],false⟩,s)

def append (s t : Storage) : Storage := ⟨s.cells ++ t.cells, s.hint || t.hint⟩

theorem transfer {s t} (hs : Sound s) (ht : Sound t) :
    Sound (take s).1 ∧ Sound (take s).2 ∧ Sound (append s t) ∧
    (possible (append s t) = false → Serial.Slot.resident ∉ (append s t).cells) := by
  have ok : Sound (append s t) := by
    simp only [Sound,append,List.mem_append,Bool.or_eq_true]
    exact Or.imp hs ht
  refine ⟨by simp [Sound,take],hs,ok,?_⟩
  intro neg mem
  have nz := List.ne_nil_of_mem mem
  simp [possible,ok mem,nz] at neg

-- A newly established array field can start at zero. An existing resident
-- field stays resident. No hint or cached lookup can promote it to local.
def ensure (slot : Serial.Slot) (zero : Bool) : Serial.Slot :=
  match slot with
  | .missing => if zero then .scalar 0 else .missing
  | x => x

def access (keys : List Key) (owner : Nat) (path : List Nat) (slot : Serial.Slot)
    (zero valid : Bool) (op : Serial.Access) (expected value : Nat) (modify : Nat → Nat) :=
  if overlap keys owner path then none
  else Serial.dispatch (ensure slot zero) valid op expected value modify

theorem local_only {keys owner path slot zero valid op expected value modify result}
    (ok : access keys owner path slot zero valid op expected value modify = some result) :
    scan keys owner path = false ∧ slot ≠ .resident ∧ valid = true ∧
    ∃ old, ensure slot zero = .scalar old ∧ Serial.transfer op old expected value modify = result := by
  unfold access at ok
  rw [prefix_exact] at ok
  split at ok
  · contradiction
  next no =>
    have h := (Serial.access_exact ..).mp ok
    refine ⟨by simpa using no, ?_, h⟩
    rintro rfl
    obtain ⟨_,eq,_⟩ := h.2
    contradiction

#print axioms prefix_exact
#print axioms transfer
#print axioms local_only
end Omega.Synchronization.Compiler.CliStorage
