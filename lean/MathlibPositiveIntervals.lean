module

public import Mathlib.Data.PNat.Interval
import all Mathlib.Data.PNat.Interval
import Mathlib.Data.List.Intervals
import Mathlib.Data.PNat.Basic

public section

namespace OmegaProofs.PositiveIntervals

set_option linter.auxLemma false

theorem IccSubtype : ∀ a b : ℕ+, Finset.Icc a b = (Finset.Icc (a : ℕ) (b : ℕ)).subtype (fun n : ℕ => 0 < n) :=
  PNat.Icc_eq_finset_subtype
theorem IccMap : ∀ a b : ℕ+, (Finset.Icc a b).map (Function.Embedding.subtype _) = Finset.Icc (a : ℕ) (b : ℕ) :=
  PNat.map_subtype_embedding_Icc
theorem IccCard : ∀ a b : ℕ+, (Finset.Icc a b).card = (b : ℕ)+1-a :=
  PNat.card_Icc
theorem IccFintype : ∀ a b : ℕ+, Fintype.card (Set.Icc a b) = (b : ℕ)+1-a :=
  PNat.card_fintype_Icc
theorem IccMem : ∀ a b x : ℕ+, x ∈ Finset.Icc a b ↔ a ≤ x ∧ x ≤ b :=
  PNat.instLocallyFiniteOrder._proof_9

theorem IcoSubtype : ∀ a b : ℕ+, Finset.Ico a b = (Finset.Ico (a : ℕ) (b : ℕ)).subtype (fun n : ℕ => 0 < n) :=
  PNat.Ico_eq_finset_subtype
theorem IcoMap : ∀ a b : ℕ+, (Finset.Ico a b).map (Function.Embedding.subtype _) = Finset.Ico (a : ℕ) (b : ℕ) :=
  PNat.map_subtype_embedding_Ico
theorem IcoCard : ∀ a b : ℕ+, (Finset.Ico a b).card = (b : ℕ)-a :=
  PNat.card_Ico
theorem IcoFintype : ∀ a b : ℕ+, Fintype.card (Set.Ico a b) = (b : ℕ)-a :=
  PNat.card_fintype_Ico
theorem IcoMem : ∀ a b x : ℕ+, x ∈ Finset.Ico a b ↔ a ≤ x ∧ x < b :=
  PNat.instLocallyFiniteOrder._proof_10

theorem IocSubtype : ∀ a b : ℕ+, Finset.Ioc a b = (Finset.Ioc (a : ℕ) (b : ℕ)).subtype (fun n : ℕ => 0 < n) :=
  PNat.Ioc_eq_finset_subtype
theorem IocMap : ∀ a b : ℕ+, (Finset.Ioc a b).map (Function.Embedding.subtype _) = Finset.Ioc (a : ℕ) (b : ℕ) :=
  PNat.map_subtype_embedding_Ioc
theorem IocCard : ∀ a b : ℕ+, (Finset.Ioc a b).card = (b : ℕ)-a :=
  PNat.card_Ioc
theorem IocFintype : ∀ a b : ℕ+, Fintype.card (Set.Ioc a b) = (b : ℕ)-a :=
  PNat.card_fintype_Ioc
theorem IocMem : ∀ a b x : ℕ+, x ∈ Finset.Ioc a b ↔ a < x ∧ x ≤ b :=
  PNat.instLocallyFiniteOrder._proof_11

theorem IooSubtype : ∀ a b : ℕ+, Finset.Ioo a b = (Finset.Ioo (a : ℕ) (b : ℕ)).subtype (fun n : ℕ => 0 < n) :=
  PNat.Ioo_eq_finset_subtype
theorem IooMap : ∀ a b : ℕ+, (Finset.Ioo a b).map (Function.Embedding.subtype _) = Finset.Ioo (a : ℕ) (b : ℕ) :=
  PNat.map_subtype_embedding_Ioo
theorem IooCard : ∀ a b : ℕ+, (Finset.Ioo a b).card = (b : ℕ)-a-1 :=
  PNat.card_Ioo
theorem IooFintype : ∀ a b : ℕ+, Fintype.card (Set.Ioo a b) = (b : ℕ)-a-1 :=
  PNat.card_fintype_Ioo
theorem IooMem : ∀ a b x : ℕ+, x ∈ Finset.Ioo a b ↔ a < x ∧ x < b :=
  PNat.instLocallyFiniteOrder._proof_12

theorem uIccSubtype : ∀ a b : ℕ+, Finset.uIcc a b = (Finset.uIcc (a : ℕ) (b : ℕ)).subtype (fun n : ℕ => 0 < n) :=
  PNat.uIcc_eq_finset_subtype
theorem uIccMap : ∀ a b : ℕ+, (Finset.uIcc a b).map (Function.Embedding.subtype _) = Finset.uIcc (a : ℕ) (b : ℕ) :=
  PNat.map_subtype_embedding_uIcc
theorem uIccCard : ∀ a b : ℕ+, (Finset.uIcc a b).card = ((b : ℤ)-(a : ℤ)).natAbs+1 :=
  PNat.card_uIcc
theorem uIccFintype : ∀ a b : ℕ+, Fintype.card (Set.uIcc a b) = ((b : ℤ)-(a : ℤ)).natAbs+1 :=
  PNat.card_fintype_uIcc

-- Each positive natural occurs once in predecessor coordinates. Lists enumerate
-- the corresponding finite sets in increasing order without duplicates.
private def lift : ℕ ↪ ℕ+ := ⟨Nat.succPNat, fun _ _ h => by simpa using congrArg PNat.natPred h⟩

private theorem lifted_mem (l : List ℕ) (x : ℕ) :
    x.succPNat ∈ l.toFinset.map lift ↔ x ∈ l := (Finset.mem_map' lift).trans List.mem_toFinset

example (lo hi : ℕ) : ((List.Ico lo hi).toFinset.map lift).card = (List.Ico lo hi).length := by
  rw [Finset.card_map, List.toFinset_card_of_nodup (List.Ico.nodup lo hi)]

example (lo hi x : ℕ) : x ∈ List.Ico lo hi ↔ (lo-x) + (x+1-hi) = 0 := by
  rw [List.Ico.mem]
  omega

example (s : Finset ℕ+) : Fintype.card (s : Set ℕ+) = s.card := Fintype.card_coe _

example (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    (s.subtype (fun n : ℕ => 0 < n)).image PNat.natPred = s.image Nat.pred := by
  apply Finset.ext
  intro x
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨a, Finset.mem_subtype.mp ha, rfl⟩
  · intro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨⟨a,hs a ha⟩, Finset.mem_subtype.mpr ha, rfl⟩

example (l : List ℕ) :
    (l.toFinset.map lift).map (Function.Embedding.subtype _) = (l.map Nat.succ).toFinset := by
  apply Finset.ext
  intro x
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨n,hn,rfl⟩ := Finset.mem_map.mp hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨n,List.mem_toFinset.mp hn,rfl⟩)
  · intro h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact Finset.mem_map.mpr ⟨lift n, Finset.mem_map_of_mem lift (List.mem_toFinset.mpr hn), rfl⟩

example (a b : ℕ) : ((List.Ico (a) (b+1)).toFinset.map lift) =
    Finset.Icc a.succPNat b.succPNat := by
  apply Finset.ext
  intro x
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, n.succPNat = x := ⟨x.natPred, PNat.succPNat_natPred x⟩
  rw [lifted_mem, List.Ico.mem, Finset.mem_Icc]
  simp
  omega

example (a b : ℕ) : ((List.Ico (a) (b)).toFinset.map lift) =
    Finset.Ico a.succPNat b.succPNat := by
  apply Finset.ext
  intro x
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, n.succPNat = x := ⟨x.natPred, PNat.succPNat_natPred x⟩
  rw [lifted_mem, List.Ico.mem, Finset.mem_Ico]
  simp

example (a b : ℕ) : ((List.Ico (a+1) (b+1)).toFinset.map lift) =
    Finset.Ioc a.succPNat b.succPNat := by
  apply Finset.ext
  intro x
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, n.succPNat = x := ⟨x.natPred, PNat.succPNat_natPred x⟩
  rw [lifted_mem, List.Ico.mem, Finset.mem_Ioc]
  simp
  omega

example (a b : ℕ) : ((List.Ico (a+1) (b)).toFinset.map lift) =
    Finset.Ioo a.succPNat b.succPNat := by
  apply Finset.ext
  intro x
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, n.succPNat = x := ⟨x.natPred, PNat.succPNat_natPred x⟩
  rw [lifted_mem, List.Ico.mem, Finset.mem_Ioo]
  simp
  omega

example (a b : ℕ) : ((List.Ico (min a b) ((max a b)+1)).toFinset.map lift) =
    Finset.uIcc a.succPNat b.succPNat := by
  apply Finset.ext
  intro x
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, n.succPNat = x := ⟨x.natPred, PNat.succPNat_natPred x⟩
  by_cases hab : a ≤ b
  · rw [Finset.uIcc_of_le (by simpa using hab), min_eq_left hab, max_eq_right hab]
    rw [lifted_mem, List.Ico.mem, Finset.mem_Icc]
    simp
    omega
  · have hba : b ≤ a := by omega
    rw [Finset.uIcc_of_ge (by simpa using hba), min_eq_right hba, max_eq_left hba]
    rw [lifted_mem, List.Ico.mem, Finset.mem_Icc]
    simp
    omega

example (a b : ℕ) : ((b : ℤ) - (a : ℤ)).natAbs = (a-b) + (b-a) := by omega

#print axioms IccSubtype
#print axioms IccMap
#print axioms IccCard
#print axioms IccFintype
#print axioms IccMem
#print axioms IcoSubtype
#print axioms IcoMap
#print axioms IcoCard
#print axioms IcoFintype
#print axioms IcoMem
#print axioms IocSubtype
#print axioms IocMap
#print axioms IocCard
#print axioms IocFintype
#print axioms IocMem
#print axioms IooSubtype
#print axioms IooMap
#print axioms IooCard
#print axioms IooFintype
#print axioms IooMem
#print axioms uIccSubtype
#print axioms uIccMap
#print axioms uIccCard
#print axioms uIccFintype

end OmegaProofs.PositiveIntervals
