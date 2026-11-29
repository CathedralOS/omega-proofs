import DependentRegularity
import DependentPiInversion

namespace Omega.FormationTyping.ContextualReduction
open Omega.Dependent Omega.IndexTyping DependentRules DependentPiInversion Contextual

-- Conversion chains can pass through types whose formation used different
-- universe expressions. Each step can independently transport a term or equality.
inductive Path (u : Nat) (Γ : Ctx n) : Tm n → Tm n → Prop where
  | refl : Path u Γ A A
  | core : Declarative.Equal A B → Sorted u Γ A → Sorted u Γ B → Path u Γ A B
  | atSort : EqD u Γ A B (.univ k l) → Path u Γ A B
  | symm : Path u Γ A B → Path u Γ B A
  | trans : Path u Γ A B → Path u Γ B C → Path u Γ A C

private theorem transport (p : Path u Γ A B) :
    (∀ {t}, HasD u Γ t A → HasD u Γ t B) ∧ (∀ {t}, HasD u Γ t B → HasD u Γ t A) ∧
    (∀ {a b}, EqD u Γ a b A → EqD u Γ a b B) ∧ (∀ {a b}, EqD u Γ a b B → EqD u Γ a b A) := by
  induction p with
  | refl => exact ⟨id,id,id,id⟩
  | core e sa sb =>
    obtain ⟨_,_,a⟩ := sa; obtain ⟨_,_,b⟩ := sb
    exact ⟨fun t => .coreConvert t e b,fun t => .coreConvert t e.symm a,
      fun h => .atType h e b,fun h => .atType h e.symm a⟩
  | atSort e =>
    obtain ⟨a,b⟩ := typed_sides e
    exact ⟨fun t => .convert t e b,fun t => .convert t (.symm e) a,
      fun h => .transportEq h e b,fun h => .transportEq h (.symm e) a⟩
  | symm _ ih => exact ⟨ih.2.1,ih.1,ih.2.2.2,ih.2.2.1⟩
  | trans _ _ a b => exact ⟨fun t => b.1 (a.1 t),fun t => a.2.1 (b.2.1 t),
      fun t => b.2.2.1 (a.2.2.1 t),fun t => a.2.2.2 (b.2.2.2 t)⟩

theorem Path.cast (p : Path u Γ A B) (t : HasD u Γ a A) : HasD u Γ a B := (transport p).1 t
theorem Path.equality (p : Path u Γ A B) (h : EqD u Γ a b A) : EqD u Γ a b B := (transport p).2.2.1 h

theorem Path.reindex (p : Path u Γ L R) (env : Environment u Γ Δ σ) : Path u Δ (sub σ L) (sub σ R) := by
  induction p with
  | refl => exact .refl
  | core eq l r =>
    obtain ⟨k,i,a⟩ := l; obtain ⟨j,m,b⟩ := r
    exact .core (eq.subst σ) ⟨k,i,substitute a _ _ env⟩ ⟨j,m,substitute b _ _ env⟩
  | atSort e => exact .atSort (substitute e _ _ env)
  | symm _ ih => exact .symm ih
  | trans _ _ a b => exact .trans a b

-- Inverting a path exposes the right codomain under the left domain. A
-- substitution from that context can then transport an actual argument.
def ProductInversion (u : Nat) : Prop :=
  ∀ {n} {Γ : Ctx n} {A R : Tm n} {B S : Tm (n+1)}, Formed u Γ →
    Path u Γ (.pi A B) (.pi R S) → Path u Γ A R ∧ Path u (.ext Γ A) B S

private def Origin (u : Nat) (Γ : Ctx n) (t T : Tm n) : Prop :=
  match t with
  | .var i => Path u Γ (Γ.get i) T
  | .univ _ l => Path u Γ (.univ .relevant (.next l)) T
  | .pi _ _ => ∃ k l, Path u Γ (.univ k l) T
  | .lam A t => ∃ C, Sorted u Γ A ∧ HasD u (.ext Γ A) t C ∧ Path u Γ (.pi A C) T
  | .app f a => ∃ A B, HasD u Γ f (.pi A B) ∧ HasD u Γ a A ∧ Path u Γ (plug a B) T

private theorem Origin.change (old : Origin u Γ t S) (e : Path u Γ S T) : Origin u Γ t T := by
  cases t with
  | var | univ => exact .trans old e
  | pi => obtain ⟨k,l,p⟩ := old; exact ⟨k,l,.trans p e⟩
  | lam => obtain ⟨C,d,b,p⟩ := old; exact ⟨C,d,b,.trans p e⟩
  | app => obtain ⟨A,B,f,a,p⟩ := old; exact ⟨A,B,f,a,.trans p e⟩

private def Generated (u : Nat) (Γ : Ctx n) : Claim n → Prop
  | .typing t T => Formed u Γ → Origin u Γ t T
  | .conversion .. => True

private theorem generated (d : Derivation u Γ c) : Generated u Γ c := by
  induction d with
  | var | sort => exact fun _ => .refl
  | pi => exact fun _ => ⟨_,_,.refl⟩
  | lam d _ b _ _ _ => exact fun _ => ⟨_,⟨_,_,d⟩,b,.refl⟩
  | app f a _ _ => exact fun _ => ⟨_,_,f,a,.refl⟩
  | coreConvert d eq s ih _ => exact fun ctx => (ih ctx).change (.core eq (regularity ctx d) ⟨_,_,s⟩)
  | convert d eq _ ih _ _ => exact fun ctx => (ih ctx).change (.atSort eq)
  | coreEq | strict | eta | lambdaEq | appEq | symm | trans | atType | transportEq => trivial

theorem variable_origin (formed : Formed u Γ) (d : HasD u Γ (.var i) T) : Path u Γ (Γ.get i) T := generated d formed
theorem sort_origin (formed : Formed u Γ) (d : HasD u Γ (.univ k l) T) : Path u Γ (.univ .relevant (.next l)) T :=
  generated d formed
theorem pi_origin (formed : Formed u Γ) (d : HasD u Γ (.pi A B) T) : ∃ k l, Path u Γ (.univ k l) T := generated d formed
theorem lambda_origin (formed : Formed u Γ) (d : HasD u Γ (.lam A t) T) :
    ∃ C, Sorted u Γ A ∧ HasD u (.ext Γ A) t C ∧ Path u Γ (.pi A C) T := generated d formed
theorem application_origin (formed : Formed u Γ) (d : HasD u Γ (.app f a) T) :
    ∃ A B, HasD u Γ f (.pi A B) ∧ HasD u Γ a A ∧ Path u Γ (plug a B) T := generated d formed

theorem reduce_step (inv : ProductInversion u) (formed : Formed u Γ) (s : Preservation.WhStep t q)
    (d : HasD u Γ t T) : HasD u Γ q T := by
  induction s generalizing T with
  | beta =>
    obtain ⟨A,B,fn,arg,target⟩ := application_origin formed d
    obtain ⟨C,_,body,pi⟩ := lambda_origin formed fn
    obtain ⟨domains,cods⟩ := inv formed pi
    have native := domains.symm.cast arg
    exact target.cast ((cods.reindex (singleEnv native)).cast (instantiate body native))
  | function _ ih =>
    obtain ⟨A,B,fn,arg,goal⟩ := application_origin formed d
    exact goal.cast (.app (ih fn) arg)

private theorem reduce_steps (inv : ProductInversion u) (formed : Formed u Γ) (p : Head.Reductions count t q)
    (d : HasD u Γ t T) : HasD u Γ q T := by
  induction p with
  | done => exact d
  | step step rest ih => exact ih (reduce_step inv formed step d)

theorem reduce_head (inv : ProductInversion u) (formed : Formed u Γ) (run : Head.run fuel t [] = some (q,left))
    (d : HasD u Γ t T) : HasD u Γ q T := reduce_steps inv formed (Head.budget_and_steps _ _ _ run).2 d

#print axioms reduce_step
#print axioms reduce_head
end Omega.FormationTyping.ContextualReduction
