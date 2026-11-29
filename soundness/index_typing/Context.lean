import Spine

namespace Omega.IndexTyping.Context
open Omega.Dependent

def Sorted (u : Nat) (Γ : Ctx n) (t : Tm n) : Prop := ∃ k l, HasType u Γ t (.univ k l)

private def PiPremises (u : Nat) (Γ : Ctx n) : Tm n → Prop
  | .pi A B => Sorted u Γ A ∧ Sorted u (.ext Γ A) B
  | _ => True

private theorem generation (h : HasType u Γ t T) : PiPremises u Γ t := by
  induction h with
  | pi a b _ _ => exact ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩
  | convDown _ _ _ _ _ _ _ ih | convUp _ _ _ _ _ _ _ ih => exact ih
  | var | sort | lam | app => trivial

theorem pi_parts (h : Sorted u Γ (.pi A B)) : Sorted u Γ A ∧ Sorted u (.ext Γ A) B := by
  obtain ⟨_,_,t⟩ := h
  exact generation t

theorem rename_cast {Γ : Ctx n} (cast : Cast u Γ A B) (ρ : Ren n m) (Δ : Ctx m) (ok : TypedRen Γ Δ ρ) :
    Cast u Δ (ren ρ A) (ren ρ B) := by
  induction cast with
  | refl => exact .refl
  | trans _ _ ih ik => exact ih.trans ik
  | down dom fam arg =>
    rw [ren_plug]
    exact .down (rename_typed dom _ _ ok) (rename_typed fam _ _ (ok.under _)) (rename_typed arg _ _ ok)
  | up dom fam arg =>
    rw [ren_plug]
    exact .up (rename_typed dom _ _ ok) (rename_typed fam _ _ (ok.under _)) (rename_typed arg _ _ ok)

-- The parameter checker extends its context with the shared domain. Use the
-- conversion in reverse on its newest variable to recover the original one.
theorem replace_binding {Γ : Ctx n} (same : Cast u Γ A B) (typed : HasType u (.ext Γ A) t C) :
    HasType u (.ext Γ B) t C := by
  have idSub : TypedSub u (.ext Γ A) (.ext Γ B) Tm.var := by
    intro i
    rw [sub_vars]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (rename_cast same.symm Fin.succ (.ext Γ B) (fun _ => rfl)).apply (.var 0)
    · exact HasType.var (Γ := .ext Γ B) j.succ
  simpa only [sub_vars] using substitution typed Tm.var (.ext Γ B) idSub

theorem replace_sorted (same : Cast u Γ A B) (typed : Sorted u (.ext Γ A) t) :
    Sorted u (.ext Γ B) t := by
  obtain ⟨k,l,h⟩ := typed
  exact ⟨k,l,replace_binding same h⟩

#print axioms pi_parts
#print axioms rename_cast
#print axioms replace_binding
end Omega.IndexTyping.Context
