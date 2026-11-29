import DependentRules

namespace Omega.FormationTyping.DependentRules
open Omega.Dependent Contextual

abbrev Sorted (u : Nat) (Γ : Ctx n) (T : Tm n) := ∃ k l, Derivation u Γ (.typing T (.univ k l))

inductive Formed (u : Nat) : {n : Nat} → Ctx n → Prop where
  | empty : Formed u .empty
  | ext : Formed u Γ → Derivation u Γ (.typing A (.univ k l)) → Formed u (.ext Γ A)

theorem Formed.of_ordinary (formed : Declarative.Formed u Γ) : Formed u Γ := by
  induction formed with
  | empty => exact .empty
  | ext _ t ih => exact .ext ih (of_typing t)

private def Scope (u : Nat) (Γ : Ctx n) : Claim n → Prop
  | .typing t T => ContextScoped u Γ → Scoped u t ∧ Scoped u T
  | .conversion _ _ _ => True

private theorem scope (d : Derivation u Γ c) : Scope u Γ c := by
  induction d with
  | var i => exact fun ctx => ⟨trivial,ctx i⟩
  | sort sc => exact fun _ => ⟨sc,sc⟩
  | pi _ _ dom cod =>
    intro ctx
    have ⟨a,al⟩ := dom ctx
    have ⟨b,bl⟩ := cod (scoped_ext ctx a)
    exact ⟨⟨a,b⟩,al,bl⟩
  | lam _ _ _ dom cod val =>
    intro ctx
    have a := (dom ctx).1
    have ext := scoped_ext ctx a
    exact ⟨⟨a,(val ext).1⟩,a,(cod ext).1⟩
  | app _ _ fn arg =>
    intro ctx
    obtain ⟨f,_,b⟩ := fn ctx
    have a := (arg ctx).1
    exact ⟨⟨f,a⟩,scoped_sub _ _ b (Fin.cases a (fun _ => trivial))⟩
  | coreConvert _ _ _ t s | convert _ _ _ t _ s => exact fun ctx => ⟨(t ctx).1,(s ctx).1⟩
  | coreEq | strict | eta | lambdaEq | appEq | symm | trans | atType | transportEq => trivial

private theorem Formed.scoped (ctx : Formed u Γ) : ContextScoped u Γ := by
  induction ctx with
  | empty => exact fun i => Fin.elim0 i
  | ext _ domain ih => exact scoped_ext ih (scope domain ih).1

private theorem Formed.lookup {Γ : Ctx n} (ctx : Formed u Γ) (i : Fin n) : Sorted u Γ (Γ.get i) := by
  induction ctx with
  | empty => exact Fin.elim0 i
  | ext _ domain ih =>
    refine Fin.cases (motive := fun j => Sorted u _ (Ctx.get _ j)) ⟨_,_,weaken domain _⟩ ?_ i
    intro j
    obtain ⟨k,l,typed⟩ := ih j
    exact ⟨k,l,weaken typed _⟩

private def PiParts (u : Nat) (Γ : Ctx n) : Tm n → Prop
  | .pi A B => Sorted u Γ A ∧ Sorted u (.ext Γ A) B
  | _ => True

private def Parts (u : Nat) (Γ : Ctx n) : Claim n → Prop
  | .typing t _ => PiParts u Γ t
  | _ => True

private theorem parts (p : Derivation u Γ c) : Parts u Γ c := by
  induction p with
  | pi a b _ _ => exact ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩
  | coreConvert _ _ _ ih _ | convert _ _ _ ih _ _ => exact ih
  | var | sort | lam | app | coreEq | strict | eta | lambdaEq | appEq | symm | trans | atType | transportEq => trivial

theorem pi_formation (typed : Derivation u Γ (.typing (.pi A B) T)) :
    Sorted u Γ A ∧ Sorted u (.ext Γ A) B := parts typed

theorem instantiate {Γ : Ctx n} (body : Derivation u (.ext Γ A) (.typing t T))
    (arg : Derivation u Γ (.typing a A)) : Derivation u Γ (.typing (plug a t) (plug a T)) := by
  apply substitute body (one a) Γ
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Derivation u _ (.typing a (plug a (wk A)))
    rwa [plug_wk]
  · change Derivation u _ (.typing (.var j) (plug a (wk (Γ.get j))))
    rw [plug_wk]; exact .var j

private def Assigned (u : Nat) (Γ : Ctx n) : Claim n → Prop
  | .typing _ T => Formed u Γ → Sorted u Γ T
  | .conversion _ _ _ => True

private theorem assigned (d : Derivation u Γ c) : Assigned u Γ c := by
  induction d with
  | var i => exact fun ctx => ctx.lookup i
  | sort sc => exact fun _ => ⟨_,_,.sort sc⟩
  | pi dom cod _ _ => exact fun ctx =>
    ⟨_,_,.sort ⟨(scope dom ctx.scoped).2,(scope cod (Formed.ext ctx dom).scoped).2⟩⟩
  | lam d c _ _ _ _ => exact fun _ => ⟨_,_,.pi d c⟩
  | app _ arg fn _ =>
    intro ctx
    obtain ⟨_,_,formed⟩ := fn ctx
    obtain ⟨k,l,body⟩ := (pi_formation formed).2
    exact ⟨k,l,instantiate body arg⟩
  | coreConvert _ _ target _ _ | convert _ _ target _ _ _ => exact fun _ => ⟨_,_,target⟩
  | coreEq | strict | eta | lambdaEq | appEq | symm | trans | atType | transportEq => trivial

theorem regularity (ctx : Formed u Γ) (d : Derivation u Γ (.typing t T)) : Sorted u Γ T := assigned d ctx

-- Extend a telescope by two related arguments, even if their own typings
-- already used strict equality or eta in dependent type formation.
structure Related (u : Nat) (Θ : Ctx m) (Γ : Ctx n) (σ τ : Sub m n) : Prop where
  left : Environment u Θ Γ σ
  right : Environment u Θ Γ τ
  terms : ∀ {t T}, Derivation u Θ (.typing t T) →
    Derivation u Γ (.conversion (sub σ t) (sub τ t) (sub σ T))

theorem Related.identity (Γ : Ctx n) : Related u Γ Γ Tm.var Tm.var := by
  have bindings : Environment u Γ Γ Tm.var := fun i => by rw [sub_vars]; exact .var i
  refine ⟨bindings,bindings,fun typed => ?_⟩
  rw [sub_vars,sub_vars]
  exact .coreEq typed typed (.beta .refl)

private theorem push_binding {Θ : Ctx m} {Γ : Ctx n} {σ : Sub m n}
    (env : Environment u Θ Γ σ) (arg : Derivation u Γ (.typing x (sub σ A))) :
    Environment u (.ext Θ A) Γ (Coherence.push x σ) := by
  have pop (t : Tm m) : sub (Coherence.push x σ) (wk t) = sub σ t := by
    rw [wk,sub_ren]; rfl
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Derivation u Γ (.typing x (sub (Coherence.push x σ) (wk A)))
    rwa [pop]
  · change Derivation u Γ (.typing (σ j) (sub (Coherence.push x σ) (wk (Θ.get j))))
    rw [pop]; exact env j

private theorem apply_related {Θ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n}
    (env : Related u Θ Γ σ τ) (dom : Derivation u Θ (.typing A (.univ kd i)))
    (left : Derivation u Γ (.typing x (sub σ A))) (right : Derivation u Γ (.typing y (sub τ A)))
    (args : Derivation u Γ (.conversion x y (sub σ A)))
    (typed : Derivation u (.ext Θ A) (.typing t T)) (family : Derivation u (.ext Θ A) (.typing T (.univ k l)))
    (cast : ∀ {a}, Derivation u Γ (.typing a (sub (Coherence.push y τ) T)) →
      Derivation u Γ (.typing a (sub (Coherence.push x σ) T))) :
    Derivation u Γ (.conversion (sub (Coherence.push x σ) t) (sub (Coherence.push y τ) t) (sub (Coherence.push x σ) T)) := by
  have lambda := Derivation.lam dom family typed
  have eq := env.terms lambda
  have lx := Derivation.app (substitute lambda σ Γ env.left) left
  have ry := Derivation.app (substitute lambda τ Γ env.right) right
  change Derivation u Γ (.typing _ (plug x (sub (upS σ) T))) at lx
  change Derivation u Γ (.typing _ (plug y (sub (upS τ) T))) at ry
  rw [Coherence.instantiate] at lx ry
  have yAtX := cast ry
  have bodyL := substitute typed _ Γ (push_binding env.left left)
  have bodyR := cast (substitute typed _ Γ (push_binding env.right right))
  have beta (s : Sub m n) (v : Tm n) :
      Declarative.Equal (.app (sub s (.lam A t)) v) (sub (Coherence.push v s) t) := by
    rw [← Coherence.instantiate]; exact .beta .contract
  have a := Derivation.coreEq bodyL lx (beta σ x).symm
  have b := Derivation.coreEq yAtX bodyR (beta τ y)
  rw [← Coherence.instantiate] at lx yAtX
  have middle := Derivation.appEq eq args lx yAtX
  change Derivation u Γ (.conversion _ _ (plug x (sub (upS σ) T))) at middle
  rw [Coherence.instantiate] at middle
  exact .trans a (.trans middle b)

theorem Related.extend {Θ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n}
    (formed : Formed u Θ) (env : Related u Θ Γ σ τ) (dom : Derivation u Θ (.typing A (.univ kd i)))
    (left : Derivation u Γ (.typing x (sub σ A))) (right : Derivation u Γ (.typing y (sub τ A)))
    (args : Derivation u Γ (.conversion x y (sub σ A))) :
    Related u (.ext Θ A) Γ (Coherence.push x σ) (Coherence.push y τ) := by
  refine ⟨push_binding env.left left,push_binding env.right right,?_⟩
  intro t T typed
  have ctx := Formed.ext formed dom
  obtain ⟨_,_,family⟩ := regularity ctx typed
  obtain ⟨_,_,sort⟩ := regularity ctx family
  have eq := apply_related env dom left right args family sort (fun p => p)
  exact apply_related env dom left right args typed family
    (fun p => .convert p (.symm eq) (substitute family _ _ (push_binding env.left left)))

private theorem wk_instance (t : Tm m) (σ : Sub m n) : wk (sub σ t) = sub (wk ∘ σ) t := ren_sub t σ Fin.succ

private theorem Related.weaken {Θ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n} (env : Related u Θ Γ σ τ) (L : Tm n) :
    Related u Θ (.ext Γ L) (wk ∘ σ) (wk ∘ τ) := by
  refine ⟨fun i => ?_,fun i => ?_,fun typed => ?_⟩
  · simpa only [wk_instance,Function.comp_apply] using DependentRules.weaken (env.left i) L
  · simpa only [wk_instance,Function.comp_apply] using DependentRules.weaken (env.right i) L
  · simpa only [wk_instance] using weaken_conversion (env.terms typed) L

theorem Related.under {Θ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n} (formed : Formed u Θ) (env : Related u Θ Γ σ τ)
    (dom : Derivation u Θ (.typing A (.univ kd i))) :
    Related u (.ext Θ A) (.ext Γ (sub σ A)) (upS σ) (upS τ) := by
  have w := env.weaken (sub σ A)
  have z : Derivation u (.ext Γ (sub σ A)) (.typing (.var 0) (sub (wk ∘ σ) A)) := by
    rw [← wk_instance]; exact .var 0
  have types := w.terms dom
  have y := Derivation.convert z types (typed_sides types).2
  exact w.extend formed dom z y (.coreEq z z (.beta .refl))

theorem Related.pi_instances {Θ : Ctx m} {Γ : Ctx n} {σ τ : Sub m n}
    (formed : Formed u Θ) (env : Related u Θ Γ σ τ)
    (dom : Derivation u Θ (.typing A (.univ kd i))) (cod : Derivation u (.ext Θ A) (.typing B (.univ kc j))) :
    Derivation u Γ (.conversion (sub σ A) (sub τ A) (.univ kd i)) ∧
    Derivation u (.ext Γ (sub σ A)) (.conversion (sub (upS σ) B) (sub (upS τ) B) (.univ kc j)) ∧
    Derivation u Γ (.conversion (sub σ (.pi A B)) (sub τ (.pi A B)) (.univ kc (.join i j))) :=
  ⟨env.terms dom,(env.under formed dom).terms cod,env.terms (.pi dom cod)⟩

#print axioms pi_formation
#print axioms instantiate
#print axioms regularity
#print axioms Related.identity
#print axioms Related.extend
#print axioms Related.pi_instances
end Omega.FormationTyping.DependentRules
