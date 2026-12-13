import PsiDispatch
import PsiNestedConservative

namespace Omega.Synchronization.Psi.V3

inductive Format where
  | compact | nested | saved
  deriving DecidableEq

def Format.tag : Format → UInt8
  | .compact => 1
  | .nested => 2
  | .saved => 3

-- Generation is the expected deployment generation supplied independently
-- of evidence. A rank vector alone is never a production certificate.
structure Payload where
  format : Format
  generation : ByteArray
  source : ByteArray
  image : ByteArray

structure ProductionArtifact where
  input : Payload
  evidence : Option Bytes

def header : Bytes := [80, 83, 73, 67, 69, 82, 84, 3]

-- Prefix-free even for arbitrary, non-UTF8 byte strings. The final image
-- needs no length because it consumes the rest of the certificate.
private def frame (source image : Bytes) : Bytes :=
  source.foldr (fun b tail => 1 :: b :: tail) (0 :: image)

private theorem framed {a b c d : Bytes} (h : frame a b = frame c d) :
    a = c ∧ b = d := by
  induction a generalizing c with
  | nil => cases c <;> simp [frame] at * <;> assumption
  | cons x xs ih =>
    cases c with
    | nil => simp [frame] at h
    | cons y ys =>
      change (1 : UInt8) :: x :: frame xs b = 1 :: y :: frame ys d at h
      simp only [List.cons.injEq, true_and] at h
      exact ⟨by rw [h.1, (ih h.2).1], (ih h.2).2⟩

def certificate (p : Payload) (ranks : Bytes) : Bytes :=
  header ++ (ranks ++ (p.format.tag :: (p.generation.data.toList ++
    frame p.source.data.toList p.image.data.toList)))

private theorem bytes_eq {a b : ByteArray} (h : a.data.toList = b.data.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

theorem certificate_injective {p q : Payload} {r t : Bytes}
    (gen : p.generation.size = 16) (other : q.generation.size = 16)
    (len : r.length = 15) (len' : t.length = 15)
    (eq : certificate p r = certificate q t) : p = q ∧ r = t := by
  simp only [certificate, List.append_cancel_left_eq] at eq
  obtain ⟨rfl, same⟩ := List.append_inj eq (len.trans len'.symm)
  obtain ⟨tag, rest⟩ := List.cons.inj same
  have format : p.format = q.format := by
    cases pf : p.format <;> cases qf : q.format <;> simp [pf, qf, Format.tag] at tag ⊢
  obtain ⟨epoch, code⟩ := List.append_inj rest (by
    simp only [Array.length_toList]
    exact gen.trans other.symm)
  obtain ⟨reference, image⟩ := framed code
  have := bytes_eq epoch
  have := bytes_eq reference
  have := bytes_eq image
  cases p
  cases q
  simp_all

-- All formats run the same frozen v2 step function. A v1 worker embeds
-- instruction-for-instruction with a single terminal return.
structure Kernel where
  count : Nat
  program : Nested.Program count

def straight (rows : Rows) : Kernel :=
  ⟨rows.length, fun i => Nested.straight (rows.get i)⟩

def trees (rows : List Nested.Code) : Kernel := ⟨rows.length, Nested.program rows⟩

def loadKernel (p : Payload) (r : Bytes) : Option Kernel :=
  let ranks := ByteArray.mk r.toArray
  match p.format with
  | .compact => (admitCompact p.source p.image ranks).map (fun e => straight e.code)
  | .saved => (dispatch p.source p.image ranks (fetchCompact p.image.data.toList)).map
      (fun row => straight [row])
  | .nested => (Nested.admit p.source p.image ranks).map trees

-- State the correspondence separately from the implementation. It names
-- every image byte, the independent reference, and the workers executed.
def Identity (p : Payload) (k : Kernel) : Prop :=
  match p.format with
  | .compact => ∃ rows, reference? p.source = some rows ∧ encode rows = p.image.data.toList ∧
      k = straight rows
  | .saved => ∃ row, reference? p.source = some [row] ∧ savedImage row = p.image.data.toList ∧
      fetchCompact p.image.data.toList = encode [row] ∧ k = straight [row]
  | .nested => ∃ rows, Nested.reference? p.source = some rows ∧
      Nested.encode rows = p.image.data.toList ∧ k = trees rows

private theorem validStraight {rows : Rows} {r : Bytes} (ok : admitted ⟨rows, r⟩) :
    Nested.check (rank r) (straight rows).program = true := by
  simp only [admitted, check, Bool.and_eq_true] at ok
  exact (Nested.conservative_check (rank r) (program rows)).trans ok.2

theorem loaded_exact {p : Payload} {r : Bytes} {k : Kernel}
    (ok : loadKernel p r = some k) :
    Identity p k ∧ Nested.check (rank r) k.program = true := by
  unfold loadKernel at ok
  dsimp only at ok
  unfold Identity
  cases fmt : p.format with
  | compact =>
    rw [fmt] at ok
    obtain ⟨e, valid, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨src, bytes, ranks, accepted⟩ := compact_exact valid
    simp only at ranks
    cases e
    simp only at ranks accepted
    subst r
    exact ⟨⟨_, src, bytes, rfl⟩, validStraight accepted⟩
  | nested =>
    rw [fmt] at ok
    obtain ⟨rows, valid, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨_, _, bytes, src, accepted⟩ := Nested.admit_exact.mp valid
    simp only at accepted
    exact ⟨⟨_, src, bytes, rfl⟩, accepted⟩
  | saved =>
    rw [fmt] at ok
    obtain ⟨row, valid, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨validated, fetched⟩ := dispatch_exact.mp valid
    obtain ⟨src, bytes, accepted, _⟩ := saved_refines validated
    simp only at accepted
    exact ⟨⟨_, src, bytes, fetched, rfl⟩, validStraight accepted⟩

#print axioms certificate_injective
#print axioms loaded_exact
end Omega.Synchronization.Psi.V3
