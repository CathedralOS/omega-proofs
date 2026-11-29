import ProductReflection
import ContextualTrace

namespace Omega.Consistency.SemanticTyping
open Omega.Dependent Omega.FormationTyping Omega.IndexTyping Declarative DependentPiInversion Contextual
open ProductReflection (RelatedCodes)
variable [w : World]

abbrev ValueEquality (Γ : Ctx n) (a b T : Tm n) := ∀ ρ {σ τ}, Envs ρ Γ σ τ →
  At ρ (sub σ T) (sub τ T) (sub σ a) (sub τ b)

def Compatible (ρ : Nat → Nat) (L R : Value) := Equal L R ∨ RelatedCodes ρ L R

theorem Compatible.symm (h : Compatible ρ L R) : Compatible ρ R L := by
  rcases h with e|⟨n,k,r,p⟩
  · exact .inl e.symm
  · exact .inr ⟨n,k,r,(meaning_laws _ p).reverse⟩

theorem Compatible.trans (h : Compatible ρ L M) (i : Compatible ρ M R) : Compatible ρ L R := by
  rcases h with e|⟨n,k,r,p⟩ <;> rcases i with f|⟨m,j,s,q⟩
  · exact .inl (e.trans f)
  · exact .inr ⟨m,j,s,replace_code q e.symm (.beta .refl)⟩
  · exact .inr ⟨n,k,r,replace_code p (.beta .refl) f⟩
  · have p' := upward p (Nat.le_max_left n m)
    have q' := upward q (Nat.le_max_right n m)
    exact .inr ⟨_,_,_,(meaning_laws _ p').comp q' (.beta .refl)⟩

private theorem left_cast (e : Compatible ρ L L') (h : At ρ L R x y) : At ρ L' R x y := by
  rcases e with core | ⟨n,k,r,c⟩
  · exact h.ordinary core (.beta .refl)
  · obtain ⟨m,j,s,p,xy⟩ := h
    cases unique c p (.beta .refl)
    have c' := upward c (Nat.le_max_left n m)
    have p' := upward p (Nat.le_max_right n m)
    have rev := (meaning_laws _ c').reverse
    exact ⟨_,_,_,(meaning_laws _ rev).comp p' (.beta .refl),xy⟩

def Change (Γ : Ctx n) (S T : Tm n) := ∀ ρ {σ τ}, Envs ρ Γ σ τ →
  Compatible ρ (sub σ S) (sub σ T)

theorem Change.core {A B : Tm n} {Γ : Ctx n} (e : Equal A B) : Change Γ A B := fun _ {_ _} _ => .inl (e.subst _)
theorem Change.refl {Γ : Ctx n} {T : Tm n} : Change Γ T T := .core (.beta .refl)
theorem Change.symm (p : Change Γ L R) : Change Γ R L := fun _ {_ _} e => (p _ e).symm
theorem Change.trans (p : Change Γ L M) (q : Change Γ M R) : Change Γ L R :=
  fun _ {_ _} e => (p _ e).trans (q _ e)

theorem Change.equality (p : Change Γ L R) (valid : ValueEquality Γ a b L) : ValueEquality Γ a b R :=
  fun ρ {_ _} e => (left_cast (p ρ e.symm) (left_cast (p ρ e) (valid ρ e)).symm).symm

private theorem pi_compatible (e : Compatible ρ (.pi A B) (.pi R S)) :
    Compatible ρ A R ∧ ∀ x, At ρ A A x x → Compatible ρ (plug x B) (plug x S) := by
  rcases e with eq|⟨n,k,r,code⟩
  · obtain ⟨a,b⟩ := PiEquality.pi_injective eq
    exact ⟨.inl a,fun x _ => .inl (b.subst (one x))⟩
  · obtain ⟨ka,d,c,_,dom,cod,_⟩ := (pi_view code).parts
    refine ⟨.inr ⟨_,_,_,dom⟩,?_⟩
    rintro x ⟨_,_,_,p,member⟩
    cases unique dom p (.beta .refl)
    exact .inr ⟨_,_,_,cod x x member⟩

theorem Change.products (p : Change Γ (.pi A B) (.pi R S)) :
    Change Γ A R ∧ Change (.ext Γ A) B S := by
  refine ⟨fun ρ {_ _} e => (pi_compatible (p ρ e)).1,?_⟩
  intro ρ σ τ env
  cases env with
  | ext e arg =>
    simpa only [Coherence.instantiate] using (pi_compatible (p ρ e)).2 _ arg.left

abbrev SemEnv (Γ : Ctx m) (Δ : Ctx n) (s : Sub m n) := ∀ ρ {σ τ}, Envs ρ Δ σ τ →
  Envs ρ Γ (sub σ ∘ s) (sub τ ∘ s)

theorem Change.reindex (p : Change Γ A B) (h : SemEnv Γ Δ s) : Change Δ (sub s A) (sub s B) := by
  intro ρ σ τ e
  simpa only [sub_sub] using p ρ (h ρ e)

-- The typing rules retain the syntax that generated each application and
-- binder. A conversion is available only when it transports interpretation.
inductive Typed (u : Nat) : {n : Nat} → Ctx n → Tm n → Tm n → Prop where
  | var (i : Fin n) : Typed u Γ (.var i) (Γ.get i)
  | sort : l.Scoped u → Typed u Γ (.univ k l) (.univ .relevant (.next l))
  | pi : Typed u Γ A (.univ ka i) → Typed u (.ext Γ A) B (.univ kb j) →
      Typed u Γ (.pi A B) (.univ kb (.join i j))
  | lam : Typed u Γ A (.univ ka i) → Typed u (.ext Γ A) B (.univ kb j) → Typed u (.ext Γ A) b B →
      Typed u Γ (.lam A b) (.pi A B)
  | app : Typed u Γ f (.pi A B) → Typed u Γ a A → Typed u Γ (.app f a) (plug a B)
  | convert : Typed u Γ t S → Change Γ S T → Typed u Γ t T

theorem Typed.interpret (p : Typed u Γ t T) : ValueEquality Γ t t T := by
  induction p with
  | var i => exact fun _ {_ _} e => e.get i
  | sort => exact fun _ {_ _} _ => at_universe.mpr ⟨_,sort_code (.beta .refl) (.beta .refl) (Nat.lt_succ_self _)⟩
  | pi _ _ a b => exact fun ρ {_ _} e => product (a ρ e) (fun xy => b ρ (.ext e xy))
  | lam _ _ _ a b t => exact fun ρ {_ _} e => lambdaPair (a ρ e) (fun xy => b ρ (.ext e xy)) (fun xy => t ρ (.ext e xy))
  | app _ _ f a => exact fun ρ {_ _} e => by simpa only [sub,sub_plug] using apply_at (f ρ e) (a ρ e)
  | convert _ path ih => exact path.equality ih

private def Embed (u : Nat) (Γ : Ctx n) : Claim n → Prop
  | .typing t T => Typed u Γ t T
  | .conversion .. => True

private theorem embed (p : DependentRules.Derivation u Γ c) : Embed u Γ c := by
  induction p with
  | var i => exact .var i
  | sort l => exact .sort l
  | pi _ _ a b => exact .pi a b
  | lam _ _ _ a b t => exact .lam a b t
  | app _ _ f a => exact .app f a
  | coreConvert _ eq _ t _ => exact .convert t (.core eq)
  | convert _ eq _ t _ _ =>
    exact .convert t (fun ρ {_ _} e => by
      obtain ⟨r,code⟩ := at_universe.mp (fundamental eq ρ e.left)
      exact .inr ⟨_,_,r,code⟩)
  | coreEq | strict | eta | lambdaEq | appEq | symm | trans | atType | transportEq => trivial

theorem Typed.of_contextual (p : HasD u Γ t T) : Typed u Γ t T := embed p
theorem Typed.of_ordinary (p : Derives u Γ t T) : Typed u Γ t T := .of_contextual (DependentRules.of_typing p)

omit w in
private theorem push_tail (σ : VEnv (n+1)) : push (σ ∘ Fin.succ) (σ 0) = σ := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem pointwise {Γ : Ctx n} (entries : ∀ i, At ρ (sub σ (Γ.get i)) (sub τ (Γ.get i)) (σ i) (τ i)) :
    Envs ρ Γ σ τ := by
  induction Γ with
  | empty => exact .empty
  | ext Γ A ih =>
    have tail := ih (σ := σ ∘ Fin.succ) (τ := τ ∘ Fin.succ) (fun i => by
      have h := entries i.succ
      change At ρ (sub σ (wk (Γ.get i))) (sub τ (wk (Γ.get i))) _ _ at h
      simpa only [wk,sub_ren,Function.comp_apply] using h)
    have head : At ρ (sub (σ ∘ Fin.succ) A) (sub (τ ∘ Fin.succ) A) (σ 0) (τ 0) := by
      have h := entries 0
      change At ρ (sub σ (wk A)) (sub τ (wk A)) _ _ at h
      simpa only [wk,sub_ren] using h
    simpa only [push_tail] using Envs.ext tail head

abbrev Substitution (u : Nat) (Γ : Ctx m) (Δ : Ctx n) (s : Sub m n) :=
  ∀ i, Typed u Δ (s i) (sub s (Γ.get i))

theorem substitution_semantic (h : Substitution u Γ Δ s) : SemEnv Γ Δ s := by
  intro ρ σ τ e
  exact pointwise (fun i => by simpa only [sub_sub,Function.comp_apply] using (h i).interpret ρ e)

private def Under (u : Nat) : Nat → {m n : Nat} → Ctx m → Ctx n → Sub m n → Prop
  | 0,_,_,Γ,Δ,s => Substitution u Γ Δ s
  | d+1,_,_,Γ,Δ,s => ∀ A, Under u d (.ext Γ A) (.ext Δ (sub s A)) (upS s)

private abbrev Stable (u : Nat) (Γ : Ctx m) (Δ : Ctx n) (s : Sub m n) := ∀ d, Under u d Γ Δ s
private theorem Stable.under (h : Stable u Γ Δ s) (A : Tm _) :
    Stable u (.ext Γ A) (.ext Δ (sub s A)) (upS s) := fun d => h (d+1) A

private theorem transform {Γ : Ctx m} (p : Typed u Γ t T) (s : Sub m n) (Δ : Ctx n) (h : Stable u Γ Δ s) :
    Typed u Δ (sub s t) (sub s T) := by
  induction p generalizing n with
  | var i => exact h 0 i
  | sort l => exact .sort l
  | pi _ _ a b => exact .pi (a _ _ h) (b _ _ (h.under _))
  | lam _ _ _ a b t => exact .lam (a _ _ h) (b _ _ (h.under _)) (t _ _ (h.under _))
  | app _ _ f a => rw [sub_plug]; exact .app (f _ _ h) (a _ _ h)
  | convert _ e ih => exact .convert (ih s Δ h) (e.reindex (substitution_semantic (h 0)))

private theorem native_stable {Γ : Ctx m} {Δ : Ctx n} (h : TypedEnvironment u Γ Δ s) : Stable u Γ Δ s := by
  intro d
  induction d generalizing m n with
  | zero => exact fun i => .of_ordinary (h i)
  | succ _ ih => exact fun A => ih (h.under A)

theorem Typed.weaken (p : Typed u Γ x X) (A : Tm _) : Typed u (.ext Γ A) (wk x) (wk X) := by
  have e : TypedEnvironment u Γ (.ext Γ A) (Tm.var ∘ Fin.succ) := fun i => by
    rw [← sub_ren,sub_vars]; exact .var i.succ
  simpa only [← sub_ren,sub_vars] using transform p _ _ (native_stable e)

private theorem under {Γ : Ctx m} {Δ : Ctx n} (h : Substitution u Γ Δ s) (A : Tm m) :
    Substitution u (.ext Γ A) (.ext Δ (sub s A)) (upS s) := by
  have through (t : Tm m) : sub (upS s) (wk t) = wk (sub s t) := by simp only [wk,sub_ren,ren_sub]; rfl
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Typed u _ (.var 0) (sub (upS s) (wk A)); rw [through]; exact .var 0
  · change Typed u _ (wk (s j)) (sub (upS s) (wk (Γ.get j))); rw [through]; exact (h j).weaken _

private theorem stable {Γ : Ctx m} {Δ : Ctx n} (h : Substitution u Γ Δ s) : Stable u Γ Δ s := by
  intro d
  induction d generalizing m n with
  | zero => exact h
  | succ _ ih => exact fun A => ih (under h A)

theorem Typed.substitute {Γ : Ctx m} {Δ : Ctx n} (p : Typed u Γ t T) (h : Substitution u Γ Δ s) :
    Typed u Δ (sub s t) (sub s T) := transform p s Δ (stable h)

theorem single {Γ : Ctx n} (t : Typed u Γ x A) : Substitution u (.ext Γ A) Γ (one x) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Typed u _ x (plug x (wk A)); rwa [plug_wk]
  · change Typed u _ (.var j) (plug x (wk (Γ.get j))); rw [plug_wk]; exact .var j

#print axioms Change.products
#print axioms Typed.interpret
#print axioms Typed.of_contextual
#print axioms Typed.substitute
end Omega.Consistency.SemanticTyping
