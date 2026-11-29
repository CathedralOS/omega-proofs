import BinderTransport

namespace Omega.FormationTyping.DependentRules
open Omega.Dependent Omega.IndexTyping Declarative Contextual

-- A type formed using strict equality or function eta can itself occur in
-- a later typing premise. All formation premises use the same judgment.
inductive Derivation (u : Nat) : {n : Nat} → Ctx n → Claim n → Prop where
  | var (i : Fin n) : Derivation u Γ (.typing (.var i) (Γ.get i))
  | sort : l.Scoped u → Derivation u Γ (.typing (.univ k l) (.univ .relevant (.next l)))
  | pi : Derivation u Γ (.typing A (.univ ka i)) → Derivation u (.ext Γ A) (.typing B (.univ kb j)) →
      Derivation u Γ (.typing (.pi A B) (.univ kb (.join i j)))
  | lam : Derivation u Γ (.typing A (.univ ka i)) → Derivation u (.ext Γ A) (.typing B (.univ kb j)) →
      Derivation u (.ext Γ A) (.typing t B) → Derivation u Γ (.typing (.lam A t) (.pi A B))
  | app : Derivation u Γ (.typing f (.pi A B)) → Derivation u Γ (.typing a A) →
      Derivation u Γ (.typing (.app f a) (plug a B))
  | coreConvert : Derivation u Γ (.typing t S) → Equal S T → Derivation u Γ (.typing T (.univ k l)) →
      Derivation u Γ (.typing t T)
  | convert : Derivation u Γ (.typing t S) → Derivation u Γ (.conversion S T (.univ k l)) →
      Derivation u Γ (.typing T (.univ k l)) → Derivation u Γ (.typing t T)
  | coreEq : Derivation u Γ (.typing a T) → Derivation u Γ (.typing b T) → Equal a b →
      Derivation u Γ (.conversion a b T)
  | strict : Derivation u Γ (.typing P (.univ .strict l)) → Derivation u Γ (.typing a P) →
      Derivation u Γ (.typing b P) → Derivation u Γ (.conversion a b P)
  | eta : Derivation u Γ (.typing f (.pi A B)) → Derivation u Γ (.typing (.pi A B) (.univ k l)) →
      Derivation u Γ (.typing (.lam A (FunctionEta.freshApp f)) (.pi A B)) →
      Derivation u Γ (.conversion f (.lam A (FunctionEta.freshApp f)) (.pi A B))
  | lambdaEq : Derivation u Γ (.typing A (.univ ka i)) → Derivation u (.ext Γ A) (.typing B (.univ kb j)) →
      Derivation u (.ext Γ A) (.conversion b c B) → Derivation u Γ (.conversion (.lam A b) (.lam A c) (.pi A B))
  | appEq : Derivation u Γ (.conversion f g (.pi A B)) → Derivation u Γ (.conversion a b A) →
      Derivation u Γ (.typing (.app f a) (plug a B)) → Derivation u Γ (.typing (.app g b) (plug a B)) →
      Derivation u Γ (.conversion (.app f a) (.app g b) (plug a B))
  | symm : Derivation u Γ (.conversion a b T) → Derivation u Γ (.conversion b a T)
  | trans : Derivation u Γ (.conversion a b T) → Derivation u Γ (.conversion b c T) → Derivation u Γ (.conversion a c T)
  | atType : Derivation u Γ (.conversion a b S) → Equal S T → Derivation u Γ (.typing T (.univ k l)) →
      Derivation u Γ (.conversion a b T)
  | transportEq : Derivation u Γ (.conversion a b S) → Derivation u Γ (.conversion S T (.univ k l)) →
      Derivation u Γ (.typing T (.univ k l)) → Derivation u Γ (.conversion a b T)

theorem of_typing (d : Derives u Γ t T) : Derivation u Γ (.typing t T) := by
  induction d with
  | var i => exact .var i
  | sort l => exact .sort l
  | pi _ _ a b => exact .pi a b
  | lam _ _ _ a b t => exact .lam a b t
  | app _ _ f a => exact .app f a
  | convert _ eq _ a b => exact .coreConvert a eq b

private theorem of_conversion (e : FunctionEta.Converts u Γ a b T) : Derivation u Γ (.conversion a b T) := by
  induction e with
  | core a b e => exact .coreEq (of_typing a) (of_typing b) e
  | symm _ ih => exact .symm ih
  | trans _ _ a b => exact .trans a b
  | atType _ e t ih => exact .atType ih e (of_typing t)
  | strict s a b => exact .strict (of_typing s) (of_typing a) (of_typing b)
  | eta f s t => exact .eta (of_typing f) (of_typing s) (of_typing t)
  | lam a b _ ih => exact .lambdaEq (of_typing a) (of_typing b) ih
  | app f a b fe ae => exact .appEq fe ae (.app (of_typing f.typed.1) (of_typing a.typed.1)) (of_typing b)

theorem of_contextual (p : Contextual.Judgment u Γ claim) : Derivation u Γ claim := by
  induction p with
  | base d => exact of_typing d
  | coreConvert _ eq b a => exact .coreConvert a eq (of_typing b)
  | convert _ _ t a b => exact .convert a b (of_typing t)
  | lam a b _ t => exact .lam (of_typing a) (of_typing b) t
  | applyValue _ _ _ f x => exact .app f x
  | known e => exact of_conversion e
  | betaEq _ _ e a b => exact .coreEq a b (.beta e)
  | etaEq _ s _ t exp => exact .eta t (of_typing s) exp
  | lambdaEq a b _ ih => exact .lambdaEq (of_typing a) (of_typing b) ih
  | strict s _ _ a b => exact .strict (of_typing s) a b
  | symm _ ih => exact .symm ih
  | trans _ _ a b => exact .trans a b
  | transportEq _ _ t a b => exact .transportEq a b (of_typing t)
  | app _ _ _ _ f x a b => exact .appEq f x a b
  | atType _ e t a => exact .atType a e (of_typing t)

abbrev Environment (u : Nat) (Γ : Ctx m) (Δ : Ctx n) (σ : Sub m n) :=
  ∀ i, Derivation u Δ (.typing (σ i) (sub σ (Γ.get i)))

-- A derivation can descend under any finite number of binders. Separating
-- this lifting step lets weakening follow first from ordinary variable
-- substitutions and then justify lifting arbitrary contextual replacements.
private def Under (u : Nat) : Nat → {m n : Nat} → Ctx m → Ctx n → Sub m n → Prop
  | 0,_,_,Γ,Δ,σ => Environment u Γ Δ σ
  | d+1,_,_,Γ,Δ,σ => ∀ A, Under u d (.ext Γ A) (.ext Δ (sub σ A)) (upS σ)

private abbrev Stable (u : Nat) (Γ : Ctx m) (Δ : Ctx n) (σ : Sub m n) := ∀ d, Under u d Γ Δ σ

private theorem Stable.under {Γ : Ctx m} {Δ : Ctx n} {σ : Sub m n} (h : Stable u Γ Δ σ) (A : Tm m) :
    Stable u (.ext Γ A) (.ext Δ (sub σ A)) (upS σ) := fun d => h (d+1) A

private theorem transform {Γ : Ctx m} (p : Derivation u Γ c) (σ : Sub m n) (Δ : Ctx n) (h : Stable u Γ Δ σ) :
    Derivation u Δ (c.substitute σ) := by
  induction p generalizing n with
  | var i => exact h 0 i
  | sort l => exact .sort l
  | pi _ _ a b => exact .pi (a _ _ h) (b _ _ (h.under _))
  | lam _ _ _ a b t => exact .lam (a _ _ h) (b _ _ (h.under _)) (t _ _ (h.under _))
  | app _ _ f a =>
    simp only [Claim.substitute,sub,sub_plug]
    exact .app (f _ _ h) (a _ _ h)
  | coreConvert _ eq _ a b => exact .coreConvert (a _ _ h) (eq.subst _) (b _ _ h)
  | convert _ _ _ a b t => exact .convert (a _ _ h) (b _ _ h) (t _ _ h)
  | coreEq _ _ eq a b => exact .coreEq (a _ _ h) (b _ _ h) (eq.subst _)
  | strict _ _ _ s a b => exact .strict (s _ _ h) (a _ _ h) (b _ _ h)
  | eta _ _ _ f s e =>
    have g := e _ _ h
    simp only [Claim.substitute,sub,FunctionEta.fresh_substitute] at g ⊢
    exact .eta (f _ _ h) (s _ _ h) g
  | lambdaEq _ _ _ a b t => exact .lambdaEq (a _ _ h) (b _ _ (h.under _)) (t _ _ (h.under _))
  | appEq _ _ _ _ f x a b =>
    have ha := a _ _ h
    have hb := b _ _ h
    simp only [Claim.substitute,sub,sub_plug] at ha hb ⊢
    exact .appEq (f _ _ h) (x _ _ h) ha hb
  | symm _ eq => exact .symm (eq _ _ h)
  | trans _ _ a b => exact .trans (a _ _ h) (b _ _ h)
  | atType _ e _ a b => exact .atType (a _ _ h) (e.subst _) (b _ _ h)
  | transportEq _ _ _ a b t => exact .transportEq (a _ _ h) (b _ _ h) (t _ _ h)

private theorem native_stable {Γ : Ctx m} {Δ : Ctx n} {σ : Sub m n} (h : TypedEnvironment u Γ Δ σ) : Stable u Γ Δ σ := by
  intro d
  induction d generalizing m n with
  | zero => exact fun i => of_typing (h i)
  | succ _ ih => exact fun A => ih (h.under A)

private theorem sub_wk (t : Tm n) : sub (Tm.var ∘ Fin.succ) t = wk t := by
  rw [← sub_ren,sub_vars]

private theorem weakening_environment (Γ : Ctx n) (A : Tm n) :
    TypedEnvironment u Γ (.ext Γ A) (Tm.var ∘ Fin.succ) := fun i => by
  rw [sub_wk]; exact .var i.succ

theorem weaken {Γ : Ctx n} (p : Derivation u Γ (.typing t T)) (A : Tm n) :
    Derivation u (.ext Γ A) (.typing (wk t) (wk T)) := by
  simpa only [Claim.substitute,sub_wk] using transform p _ _ (native_stable (weakening_environment Γ A))

theorem weaken_conversion {Γ : Ctx n} (p : Derivation u Γ (.conversion a b T)) (A : Tm n) :
    Derivation u (.ext Γ A) (.conversion (wk a) (wk b) (wk T)) := by
  simpa only [Claim.substitute,sub_wk] using transform p _ _ (native_stable (weakening_environment Γ A))

private theorem Environment.under {Γ : Ctx m} {Δ : Ctx n} {σ : Sub m n} (h : Environment u Γ Δ σ) (A : Tm m) :
    Environment u (.ext Γ A) (.ext Δ (sub σ A)) (upS σ) := by
  have through (t : Tm m) : sub (upS σ) (wk t) = wk (sub σ t) := by simp only [wk,sub_ren,ren_sub]; rfl
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Derivation u _ (.typing (.var 0) (sub (upS σ) (wk A)))
    rw [through]; exact .var 0
  · change Derivation u _ (.typing (wk (σ j)) (sub (upS σ) (wk (Γ.get j))))
    rw [through]; exact weaken (h j) _

private theorem contextual_stability {Γ : Ctx m} {Δ : Ctx n} {σ : Sub m n} (h : Environment u Γ Δ σ) :
    Stable u Γ Δ σ := by
  intro d
  induction d generalizing m n with
  | zero => exact h
  | succ _ ih => exact fun A => ih (h.under A)

theorem substitute {Γ : Ctx m} (p : Derivation u Γ c) (σ : Sub m n) (Δ : Ctx n) (h : Environment u Γ Δ σ) :
    Derivation u Δ (c.substitute σ) := transform p σ Δ (contextual_stability h)

-- A binder in the right operand can use a different, contextually equal
-- domain. Preserve the complete body judgment while changing that binder.
theorem under_converted_domain {Γ : Ctx n} (domains : Derivation u Γ (.conversion L R (.univ k l)))
    (target : Derivation u Γ (.typing R (.univ k l))) (body : Derivation u (.ext Γ R) c) :
    Derivation u (.ext Γ L) c := by
  have h : Environment u (.ext Γ R) (.ext Γ L) Tm.var := fun i => by
    rw [sub_vars]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .convert (.var 0) (weaken_conversion domains L) (weaken target L)
    · exact .var j.succ
  have result := substitute body Tm.var _ h
  cases c <;> simpa only [Claim.substitute,sub_vars] using result

private def Subjects (u : Nat) (Γ : Ctx n) : Claim n → Prop
  | .typing _ _ => True
  | .conversion a b T => Derivation u Γ (.typing a T) ∧ Derivation u Γ (.typing b T)

private theorem subjects (p : Derivation u Γ claim) : Subjects u Γ claim := by
  induction p with
  | var | sort | pi | lam | app | coreConvert | convert => trivial
  | coreEq a b _ _ _ | eta a _ b _ _ _ => exact ⟨a,b⟩
  | strict _ a b _ _ _ => exact ⟨a,b⟩
  | lambdaEq d c _ _ _ ih => exact ⟨.lam d c ih.1,.lam d c ih.2⟩
  | appEq _ _ a b _ _ _ _ => exact ⟨a,b⟩
  | symm _ ih => exact ih.symm
  | trans _ _ l r => exact ⟨l.1,r.2⟩
  | atType _ e t ih _ => exact ⟨.coreConvert ih.1 e t,.coreConvert ih.2 e t⟩
  | transportEq _ e t ih _ _ => exact ⟨.convert ih.1 e t,.convert ih.2 e t⟩

theorem typed_sides (p : Derivation u Γ (.conversion a b T)) :
    Derivation u Γ (.typing a T) ∧ Derivation u Γ (.typing b T) := subjects p

theorem eta_expansion (f : Derivation u Γ (.typing t (.pi A B)))
    (domain : Derivation u Γ (.typing A (.univ kd i))) (codomain : Derivation u (.ext Γ A) (.typing B (.univ kc j))) :
    Derivation u Γ (.conversion t (.lam A (FunctionEta.freshApp t)) (.pi A B)) := by
  have fresh : Derivation u (.ext Γ A) (.typing (FunctionEta.freshApp t) B) := by
    rw [← FunctionEta.cancel_fresh B]
    exact .app (weaken f A) (.var 0)
  exact .eta f (.pi domain codomain) (.lam domain codomain fresh)

private theorem opened_family {A : Tm m} {B : Tm (m+1)} (σ : Sub m n) :
    Equal (.app (wk (sub σ (.lam A B))) (.var 0)) (sub (upS σ) B) := by
  have step : Equal (.app (wk (sub σ (.lam A B))) (.var 0))
    (plug (.var 0) (ren (upR Fin.succ) (sub (upS σ) B))) := .beta .contract
  simpa only [FunctionEta.cancel_fresh] using step

-- An earlier argument can change both the domain of the next Pi and
-- the types appearing in its codomain. Abstract the original codomain
-- in the shared telescope, then apply its two instances to the same fresh
-- variable. That variable has the right domain by contextual transport.
theorem pi_instantiations {Θ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n}
    (formed : Formed u Θ) (env : Coherence.Environment u Θ Γ σ τ)
    (dom : Derives u Θ A (.univ kd i)) (cod : Derives u (.ext Θ A) B (.univ kc j)) :
    Derivation u Γ (.conversion (sub σ A) (sub τ A) (.univ kd i)) ∧
    Derivation u (.ext Γ (sub σ A)) (.conversion (sub (upS σ) B) (sub (upS τ) B) (.univ kc j)) ∧
    Derivation u Γ (.conversion (sub σ (.pi A B)) (sub τ (.pi A B)) (.univ kc (.join i j))) := by
  have domains := of_contextual (env.terms dom)
  refine ⟨domains,?_,of_contextual (env.terms (Derives.pi dom cod))⟩
  have scope := (cod.scope (Formed.ext formed dom).scope).2
  have families := of_contextual (env.terms (Derives.lam dom (.sort scope) cod))
  have both := weaken_conversion families (sub σ A)
  have f := (typed_sides both).1
  have g := (typed_sides both).2
  have z : Derivation u (.ext Γ (sub σ A)) (.typing (.var 0) (wk (sub σ A))) := .var 0
  have lx := Derivation.app f z
  have rx := Derivation.app g z
  have same := Derivation.appEq both (.coreEq z z (.beta .refl)) lx rx
  have dl := of_typing (Declarative.substitute cod (upS σ) _ (TypedEnvironment.under env.left A))
  have dr := of_typing (Declarative.substitute cod (upS τ) _ (TypedEnvironment.under env.right A))
  have dr' := under_converted_domain domains (typed_sides domains).2 dr
  have left := Derivation.coreEq lx dl (opened_family σ)
  have right := Derivation.coreEq rx dr' (opened_family τ)
  exact .trans (.symm left) (.trans same right)

-- With z : F q the identity function on H z is ordinarily well-typed.
-- Moving that entire lambda under z : F p also moves its assigned Pi
-- type. In the earlier judgment every assigned type had to be formed
-- using only beta and universe equality, which excludes this instance.
theorem strict_dependent_body : ∃ (Γ : Ctx 5) (L R : Tm 5) (t T : Tm 6),
    Formed 0 (.ext Γ L) ∧ Formed 0 (.ext Γ R) ∧
    Derives 0 (.ext Γ R) t T ∧ Derivation 0 (.ext Γ L) (.typing t T) ∧ ¬ Has 0 (.ext Γ L) t T := by
  let U {n} : Tm n := .univ .relevant (.lit 0)
  obtain ⟨Γ,L,R,ctx,left,right,fibers,apart⟩ := BinderTransport.distinct_domains
  let H := Tm.pi R U
  let Δ := Ctx.ext Γ H
  let X : Tm 6 := .app (.var 1) (.var 0)
  have family : Formed 0 Δ := .ext ctx (.pi right (.sort trivial))
  have sl : Derives 0 Δ (wk L) U := Declarative.rename left Fin.succ _ (fun _ => rfl)
  have sr : Derives 0 Δ (wk R) U := Declarative.rename right Fin.succ _ (fun _ => rfl)
  have x : Derives 0 (.ext Δ (wk R)) X U := by
    have h : Derives 0 (.ext Δ (wk R)) (.var 1) (.pi (wk (wk R)) U) := .var 1
    exact .app h (.var 0)
  have next : Derives 0 (.ext (.ext Δ (wk R)) X) (wk X) U :=
    Declarative.rename x Fin.succ _ (fun _ => rfl)
  have body : Derives 0 (.ext Δ (wk R)) (.lam X (.var 0)) (.pi X (wk X)) := .lam x next (.var 0)
  have eq : Derivation 0 Δ (.conversion (wk L) (wk R) U) := weaken_conversion (of_contextual fibers) H
  refine ⟨Δ,wk L,wk R,_,_,.ext family sl,.ext family sr,body,
    under_converted_domain eq (of_typing sr) (of_typing body),?_⟩
  intro impossible
  have valid : Formed 0 (.ext Δ (wk L)) := .ext family sl
  obtain ⟨_,_,whole⟩ := has_sorted valid impossible
  obtain ⟨_,_,formedX⟩ := (pi_parts whole).1
  have h : Derives 0 (.ext Δ (wk L)) (.var 1) (.pi (wk (wk R)) U) := .var 1
  have z := (application_parts valid formedX h).1
  have native : Derives 0 (.ext Δ (wk L)) (.var 0) (wk (wk L)) := .var 0
  exact apart (BinderTransport.unweaken_equal (BinderTransport.unweaken_equal (type_unique native z)))

#print axioms of_contextual
#print axioms substitute
#print axioms under_converted_domain
#print axioms typed_sides
#print axioms eta_expansion
#print axioms pi_instantiations
#print axioms strict_dependent_body
end Omega.FormationTyping.DependentRules
