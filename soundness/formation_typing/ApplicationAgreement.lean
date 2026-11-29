import TypeUniqueness

namespace Omega.FormationTyping.Declarative
open Omega.Dependent Omega.IndexTyping

-- The two subjects need only be typable individually. Their given types
-- can differ. This stronger conclusion can justify a later comparison.
def Agree (u : Nat) (Γ : Ctx n) (a b : Tm n) := ∀ {L R},
  Formed u Γ → Derives u Γ a L → Derives u Γ b R → Equal L R

theorem agree_same (eq : a = b) : Agree u Γ a b := by
  subst b
  exact fun _ l r => type_unique l r

theorem agree_heads (lh : Head.run fuel a [] = some (h,mid))
    (rh : Head.run mid b [] = some (j,left)) (p : Agree u Γ h j) : Agree u Γ a b :=
  fun formed ta tb => p formed (head_preserves formed ta lh) (head_preserves formed tb rh)

theorem Equal.replace_args (t : Tm m) (σ τ : Sub m n) (e : ∀ i, Equal (σ i) (τ i)) :
    Equal (sub σ t) (sub τ t) := by
  have under {m n} (σ τ : Sub m n) (h : ∀ i, Equal (σ i) (τ i)) (i : Fin (m+1)) :
      Equal (upS σ i) (upS τ i) := by
    refine Fin.cases (.beta .refl) (fun j => ?_) i
    exact (h j).rename Fin.succ
  induction t generalizing n with
  | var i => exact e i
  | univ => exact .beta .refl
  | pi _ _ l r => exact .pi (l _ _ e) (r _ _ (under _ _ e))
  | lam _ _ l r => exact .lam (l _ _ e) (r _ _ (under _ _ e))
  | app _ _ l r => exact .app (l _ _ e) (r _ _ e)

theorem Equal.plug_arg {a b : Tm n} (e : Equal a b) (B : Tm (n+1)) :
    Equal (plug (a : Tm n) B) (plug b B) :=
  Equal.replace_args B _ _ (fun i => Fin.cases e (fun _ => Equal.beta .refl) i)

abbrev Typable (u : Nat) (Γ : Ctx n) (g : Tm n) := ∃ G, Derives u Γ g G

theorem Agree.right_type (eq : Agree u Γ f g) (formed : Formed u Γ)
    (left : Derives u Γ f F) (right : Typable u Γ g) : Derives u Γ g F := by
  obtain ⟨_,r⟩ := right
  obtain ⟨_,_,s⟩ := regularity formed left
  exact .convert r (eq formed left r).symm s

theorem agree_applications (fn : Formed u Γ → Derives u Γ f (.pi A B))
    (other : Formed u Γ → Typable u Γ g → Derives u Γ g (.pi A B))
    (fiber : Equal (plug x B) (plug y B)) : Agree u Γ (.app f x) (.app g y) := by
  intro L R formed l r
  have leftType := (application_parts formed l (fn formed)).2
  have rightType := (application_parts formed r (other formed (app_function_typable r))).2
  exact leftType.symm.trans (fiber.trans rightType)

#print axioms agree_heads
#print axioms Equal.plug_arg
#print axioms Agree.right_type
#print axioms agree_applications
end Omega.FormationTyping.Declarative
