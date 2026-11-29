import Head

namespace Omega.IndexTyping.ParamAgreement
open Omega.Dependent

open Omega.IndexTyping.Preservation (WhStep)

/-- Compatible beta equivalence on the scoped terms. Its congruence under
    annotations, binder bodies and arguments is explicit in the relation. -/
inductive Beta : {n : Nat} → Tm n → Tm n → Prop where
  | refl : Beta t t
  | symm : Beta t q → Beta q t
  | trans : Beta t q → Beta q r → Beta t r
  | contract : Beta (.app (.lam A b) a) (plug a b)
  | pi : Beta A A' → Beta B B' → Beta (.pi A B) (.pi A' B')
  | lam : Beta A A' → Beta b b' → Beta (.lam A b) (.lam A' b')
  | app : Beta f f' → Beta a a' → Beta (.app f a) (.app f' a')

theorem Beta.rename {a b : Tm m} (h : Beta a b) (ρ : Ren m n) :
    Beta (ren ρ a) (ren ρ b) := by
  induction h generalizing n with
  | refl => exact .refl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih jk => exact (ih ρ).trans (jk ρ)
  | contract => rw [ren_plug]; exact .contract
  | pi _ _ ih jk => exact .pi (ih ρ) (jk (upR ρ))
  | lam _ _ ih jk => exact .lam (ih ρ) (jk (upR ρ))
  | app _ _ ih jk => exact .app (ih ρ) (jk ρ)

theorem Beta.substitute {a b : Tm m} (h : Beta a b) (σ : Sub m n) :
    Beta (sub σ a) (sub σ b) := by
  induction h generalizing n with
  | refl => exact .refl
  | symm _ ih => exact (ih σ).symm
  | trans _ _ ih jk => exact (ih σ).trans (jk σ)
  | contract => rw [sub_plug]; exact .contract
  | pi _ _ ih jk => exact .pi (ih σ) (jk (upS σ))
  | lam _ _ ih jk => exact .lam (ih σ) (jk (upS σ))
  | app _ _ ih jk => exact .app (ih σ) (jk σ)

def Agree (σ τ : Sub m n) := ∀ i, Beta (σ i) (τ i)

theorem Agree.under {σ τ : Sub m n} (h : Agree σ τ) : Agree (upS σ) (upS τ) := by
  intro i
  exact Fin.cases Beta.refl (fun j => (h j).rename Fin.succ) i

theorem substitute_agree (t : Tm m) {σ τ : Sub m n} (h : Agree σ τ) :
    Beta (sub σ t) (sub τ t) := by
  induction t generalizing n with
  | var i => exact h i
  | univ => exact .refl
  | pi _ _ ih jk => exact .pi (ih h) (jk h.under)
  | lam _ _ ih jk => exact .lam (ih h) (jk h.under)
  | app _ _ ih jk => exact .app (ih h) (jk h)

theorem substitute_congr {a b : Tm m} {σ τ : Sub m n} (h : Beta a b) (env : Agree σ τ) :
    Beta (sub σ a) (sub τ b) := (h.substitute σ).trans (substitute_agree b env)

theorem wh_compatible {a b : Tm n} (step : WhStep a b) : Beta a b := by
  induction step with
  | beta => exact .contract
  | function _ ih => exact .app ih .refl

theorem steps_compatible {t v : Tm n} (steps : Head.Reductions k t v) : Beta t v := by
  induction steps with
  | done => exact .refl
  | step st _ ih => exact (wh_compatible st).trans ih

theorem run_compatible {t v : Tm n} {pending : List (Tm n)}
    (finished : Head.run fuel t pending = some (v,left)) : Beta (pending.foldl Tm.app t) v :=
  steps_compatible (Head.budget_and_steps _ _ _ finished).2

/-- Source arguments are in declaration order, oldest first. In the template
    they are de Bruijn variables, so the newest prior index is variable zero. -/
def prefixEnv (ambient : Sub m n) (params : Fin p → Tm n) (prior : Fin k → Tm n) :
    Sub (m+p+k) n := fun j =>
  if hk : j.val < k then prior ⟨k-1-j.val, by omega⟩
  else if hp : j.val < k+p then params ⟨k+p-1-j.val, by omega⟩
  else ambient ⟨j.val-k-p, by omega⟩

theorem prefix_parameter (ambient : Sub m n) (params : Fin p → Tm n) (prior : Fin k → Tm n) (i : Fin p) :
    prefixEnv ambient params prior ⟨k+(p-1-i.val),by omega⟩ = params i := by
  unfold prefixEnv
  dsimp only
  rw [dite_eq_right (by omega),dite_eq_left (by omega)]
  apply congrArg params
  apply Fin.ext
  dsimp
  omega

theorem prefix_prior (ambient : Sub m n) (params : Fin p → Tm n) (prior : Fin k → Tm n) (i : Fin k) :
    prefixEnv ambient params prior ⟨k-1-i.val,by omega⟩ = prior i := by
  unfold prefixEnv
  dsimp only
  rw [dite_eq_left (by omega)]
  apply congrArg prior
  apply Fin.ext
  dsimp
  omega

def protect (σ : Sub m n) : (d : Nat) → Sub (m+d) (n+d)
  | 0 => σ
  | d+1 => upS (protect σ d)

theorem protected_agreement {σ τ : Sub m n} (h : Agree σ τ) (d : Nat) :
    Agree (protect σ d) (protect τ d) := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.under

/-- The parser expects source parameter i at de Bruijn position
    depth + (p - 1 - i), where depth counts the constructor fields after it. -/
def parameter (depth : Nat) (fits : depth+p ≤ n) (i : Fin p) : Tm n :=
  .var ⟨depth+(p-1-i.val), by omega⟩

theorem normalize_prefix (ambient : Sub m n) (params : Fin p → Tm n) (prior : Fin k → Tm n)
    (depth : Nat) (fits : depth+p ≤ n)
    (accepted : ∀ i, ∃ fuel left, Head.run fuel (params i) [] = some (parameter depth fits i,left)) :
    Agree (prefixEnv ambient params prior) (prefixEnv ambient (parameter depth fits) prior) := by
  intro j
  unfold prefixEnv
  split
  · exact .refl
  · split
    · obtain ⟨_,_,ok⟩ := accepted _
      exact run_compatible ok
    · exact .refl

theorem index_domain_agreement (ambient : Sub m n) (params : Fin p → Tm n) (prior : Fin k → Tm n)
    (depth : Nat) (fits : depth+p ≤ n)
    (accepted : ∀ i, ∃ fuel left, Head.run fuel (params i) [] = some (parameter depth fits i,left))
    (d : Nat) (D : Tm (m+p+k+d)) :
    Beta (sub (protect (prefixEnv ambient params prior) d) D)
         (sub (protect (prefixEnv ambient (parameter depth fits) prior) d) D) :=
  substitute_agree D (protected_agreement (normalize_prefix ambient params prior depth fits accepted) d)

/-- This judgment retains a kernel-calculus typing derivation at an actual
    domain and separately witnesses its compatible relation to the desired domain. -/
def TypedModulo (u : Nat) (Γ : Ctx n) (x D : Tm n) : Prop :=
  ∃ A, HasType u Γ x A ∧ Beta A D

theorem typed_canonical_index (ambient : Sub m n) (params : Fin p → Tm n) (prior : Fin k → Tm n)
    (depth : Nat) (fits : depth+p ≤ n)
    (accepted : ∀ i, ∃ fuel left, Head.run fuel (params i) [] = some (parameter depth fits i,left))
    (d : Nat) (D : Tm (m+p+k+d)) (Γ : Ctx (n+d)) (x : Tm (n+d))
    (typed : HasType u Γ x (sub (protect (prefixEnv ambient params prior) d) D)) :
    TypedModulo u Γ x (sub (protect (prefixEnv ambient (parameter depth fits) prior) d) D) :=
  ⟨_,typed,index_domain_agreement ambient params prior depth fits accepted d D⟩

namespace Example
-- Two parameters beneath two fields. Keep source order in the caller array.
theorem required_ordinals :
    List.ofFn (parameter (p:=2) (n:=5) 2 (by decide)) = [.var 3,.var 2] := by rfl

private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev G₀ : Ctx 1 := .ext .empty (.pi U U)
private abbrev G₁ : Ctx 2 := .ext G₀ U
private def expanded (x : Tm n) : Tm n := .app (.lam U (.var 0)) x
-- The last variable is declared at F ((λ X, X) P). In the full context the
-- terms F, P, and this variable occur at indices 2, 1 and 0, respectively.
private abbrev G : Ctx 3 := .ext G₁ (.app (.var 1) (expanded (.var 0)))
private def actual : Fin 1 → Tm 3 := fun _ => expanded (.var 1)
private def globals : Sub 1 3 := fun _ => .var 2
private def previous : Fin 0 → Tm 3 := Fin.elim0
private def template : Tm 2 := .app (.var 1) (.var 0)

private theorem well_formed : WellFormed 0 G := by
  have sort : ∀ {n} (Γ : Ctx n), HasType 0 Γ U (.univ .relevant (.next (.lit 0))) :=
    fun _ => .sort trivial
  have domainF := HasType.pi (sort .empty) (sort (.ext .empty U))
  have g0 : WellFormed 0 G₀ := .ext .empty domainF
  have g1 : WellFormed 0 G₁ := .ext g0 (sort G₀)
  have idP : HasType 0 G₁ (expanded (.var 0)) U :=
    HasType.app (HasType.lam (sort G₁) (sort (.ext G₁ U)) (.var 0)) (.var 0)
  have f : HasType 0 G₁ (.var 1) (.pi U U) := .var 1
  exact .ext g1 (HasType.app f idP)

theorem under_application :
    WellFormed 0 G ∧
    Head.run 1 (actual 0) [] = some (.var 1,0) ∧
    Head.run 1 (.app (.var 2) (actual 0)) [] = some (.app (.var 2) (actual 0),1) ∧
    (.app (.var (2 : Fin 3)) (actual 0) : Tm 3) ≠ .app (.var 2) (.var 1) ∧
    HasType 0 G (.var 0) (.app (.var 2) (actual 0)) ∧
    TypedModulo 0 G (.var 0) (.app (.var 2) (.var 1)) := by
  have accepted : ∀ i, ∃ fuel left, Head.run fuel (actual i) [] = some (parameter 1 (by decide) i,left) := by
    intro i
    have : i = 0 := Fin.ext (by omega)
    subst i
    exact ⟨1,0,rfl⟩
  have witness : HasType 0 G (.var 0) (.app (.var 2) (actual 0)) := .var 0
  exact ⟨well_formed,rfl,rfl,(by intro h; cases h),witness,
    typed_canonical_index globals actual previous 1 (by decide) accepted 0 template G (.var 0) witness⟩

end Example

#print axioms prefix_parameter
#print axioms prefix_prior
#print axioms Example.under_application
#print axioms Beta.rename
#print axioms substitute_congr
#print axioms run_compatible
#print axioms index_domain_agreement
#print axioms typed_canonical_index
end Omega.IndexTyping.ParamAgreement
