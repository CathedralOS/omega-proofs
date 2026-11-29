import SubjectReduction

namespace Omega.FormationTyping.FunctionEta
open Omega.Dependent Omega.IndexTyping Omega.FormationTyping.Declarative

def freshApp (f : Tm n) : Tm (n+1) := .app (wk f) (.var 0)

-- The eta rule is indexed by the checked function type. Equality of two
-- bodies is a conversion judgment in the extended context.
inductive Converts (u : Nat) : {n : Nat} → Ctx n → Tm n → Tm n → Tm n → Prop where
  | core : Derives u Γ a T → Derives u Γ b T → Equal a b → Converts u Γ a b T
  | symm : Converts u Γ a b T → Converts u Γ b a T
  | trans : Converts u Γ a b T → Converts u Γ b c T → Converts u Γ a c T
  | atType : Converts u Γ a b S → Equal S T → Derives u Γ T (.univ k l) → Converts u Γ a b T
  | strict : Derives u Γ T (.univ .strict l) → Derives u Γ a T → Derives u Γ b T → Converts u Γ a b T
  | eta : Derives u Γ f (.pi A B) → Derives u Γ (.pi A B) (.univ k l) →
      Derives u Γ (.lam A (freshApp f)) (.pi A B) → Converts u Γ f (.lam A (freshApp f)) (.pi A B)
  | lam : Derives u Γ A (.univ ka i) → Derives u (.ext Γ A) B (.univ kb j) →
      Converts u (.ext Γ A) t v B → Converts u Γ (.lam A t) (.lam A v) (.pi A B)
  | app : Converts u Γ f g (.pi A B) → Converts u Γ a b A →
      Derives u Γ (.app g b) (plug a B) → Converts u Γ (.app f a) (.app g b) (plug a B)

theorem Converts.typed (eq : Converts u Γ a b T) : Derives u Γ a T ∧ Derives u Γ b T := by
  induction eq with
  | core a b _ => exact ⟨a,b⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ⟨ih.1,jh.2⟩
  | atType _ e t ih => exact ⟨.convert ih.1 e t,.convert ih.2 e t⟩
  | strict _ a b => exact ⟨a,b⟩
  | eta f _ ex => exact ⟨f,ex⟩
  | lam a b _ ih => exact ⟨.lam a b ih.1,.lam a b ih.2⟩
  | app _ _ right fn arg => exact ⟨.app fn.1 arg.1,right⟩

-- Applying the weakened function to the new variable leaves its dependent
-- codomain exactly as it was written under the binder.
theorem cancel_fresh (B : Tm (n+1)) : plug (.var 0) (ren (upR (@Fin.succ n)) B) = B := by
  rw [plug,sub_ren]
  have id : one (.var (0 : Fin (n+1))) ∘ upR (@Fin.succ n) = Tm.var := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [id,sub_vars]

theorem fresh_typed (fn : Derives u Γ f (.pi A B)) :
    Derives u (.ext Γ A) (freshApp f) B := by
  have lifted := rename fn Fin.succ (.ext Γ A) (fun _ => rfl)
  have arg : Derives u (.ext Γ A) (.var 0) (wk A) := .var 0
  have app := Derives.app lifted arg
  simpa only [freshApp,ren,cancel_fresh] using app

def bodyAt (t : Tm n) : Tm (n+1) :=
  match t with
  | .lam _ b => b
  | other => freshApp other

theorem body_typed (formed : Formed u Γ) (typed : Derives u Γ f (.pi A B)) :
    Derives u (.ext Γ A) (bodyAt f) B := by
  have applied := fresh_typed typed
  cases f with
  | var | univ | pi | app => exact applied
  | lam D b =>
    obtain ⟨_,_,piSort⟩ := regularity formed typed
    obtain ⟨_,_,a⟩ := (pi_parts piSort).1
    have step : Preservation.WhStep (freshApp (.lam D b)) (plug (.var 0) (ren (upR Fin.succ) b)) := .beta
    simpa only [bodyAt,cancel_fresh] using wh_preserves (.ext formed a) applied step

theorem expand (formed : Formed u Γ) (fn : Derives u Γ f (.pi A B)) :
    Converts u Γ f (.lam A (bodyAt f)) (.pi A B) := by
  obtain ⟨_,_,piSort⟩ := regularity formed fn
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts piSort
  have lifted := Derives.lam dom cod (fresh_typed fn)
  have canonical := Derives.lam dom cod (body_typed formed fn)
  refine (Converts.eta fn piSort lifted).trans (.core lifted canonical (.lam (.beta .refl) ?_))
  cases f with
  | var | univ | pi | app => exact .beta .refl
  | lam D b =>
    have e : Equal (freshApp (.lam D b)) (plug (.var 0) (ren (upR Fin.succ) b)) := .beta .contract
    simpa only [bodyAt,cancel_fresh] using e

theorem from_bodies (formed : Formed u Γ) (f : Derives u Γ t (.pi A B)) (g : Derives u Γ q (.pi A B))
    (child : Converts u (.ext Γ A) (bodyAt t) (bodyAt q) B) : Converts u Γ t q (.pi A B) := by
  obtain ⟨_,_,piSort⟩ := regularity formed f
  obtain ⟨⟨_,_,dom⟩,⟨_,_,cod⟩⟩ := pi_parts piSort
  exact (expand formed f).trans ((Converts.lam dom cod child).trans (expand formed g).symm)

#print axioms Converts.typed
#print axioms cancel_fresh
#print axioms fresh_typed
#print axioms body_typed
#print axioms expand
#print axioms from_bodies
end Omega.FormationTyping.FunctionEta
