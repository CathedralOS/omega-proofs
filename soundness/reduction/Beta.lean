-- Type preservation for beta reduction in the simply typed fragment of
-- Omega with Two, variables, annotated lambdas and applications.
namespace Omega.Simple

inductive Ty where
  | two | arrow (domain codomain : Ty)

inductive Term where
  | var (index : Nat) | zero | one
  | lam (domain : Ty) (body : Term)
  | app (fn arg : Term)

inductive Typed : List Ty → Term → Ty → Prop where
  | var : Γ[i]? = some A → Typed Γ (.var i) A
  | zero : Typed Γ .zero .two
  | one : Typed Γ .one .two
  | lam : Typed (A :: Γ) b B → Typed Γ (.lam A b) (.arrow A B)
  | app : Typed Γ f (.arrow A B) → Typed Γ x A → Typed Γ (.app f x) B

def underRename (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => f i + 1

def rename (f : Nat → Nat) : Term → Term
  | .var i => .var (f i)
  | .zero => .zero
  | .one => .one
  | .lam A b => .lam A (rename (underRename f) b)
  | .app g x => .app (rename f g) (rename f x)

def Renames (f : Nat → Nat) (Γ Δ : List Ty) : Prop :=
  ∀ i A, Γ[i]? = some A → Δ[f i]? = some A

theorem underRename_ok (h : Renames f Γ Δ) : Renames (underRename f) (A :: Γ) (A :: Δ) := by
  intro i X hx
  cases i with
  | zero => exact hx
  | succ i => exact h i X hx

theorem rename_typed (d : Typed Γ t T) (h : Renames f Γ Δ) :
    Typed Δ (rename f t) T := by
  induction d generalizing Δ f with
  | var hx => exact .var (h _ _ hx)
  | zero => exact .zero
  | one => exact .one
  | lam _ ih => exact .lam (ih (underRename_ok h))
  | app _ _ ihf ihx => exact .app (ihf h) (ihx h)

def underSubst (σ : Nat → Term) : Nat → Term
  | 0 => .var 0
  | i + 1 => rename Nat.succ (σ i)

def subst (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .one => .one
  | .lam A b => .lam A (subst (underSubst σ) b)
  | .app f x => .app (subst σ f) (subst σ x)

def Substitutes (σ : Nat → Term) (Γ Δ : List Ty) : Prop :=
  ∀ i A, Γ[i]? = some A → Typed Δ (σ i) A

theorem underSubst_ok (h : Substitutes σ Γ Δ) : Substitutes (underSubst σ) (A :: Γ) (A :: Δ) := by
  intro i X hx
  cases i with
  | zero => exact .var hx
  | succ i => exact rename_typed (h i X hx) (fun _ _ h => h)

theorem subst_typed (d : Typed Γ t T) (h : Substitutes σ Γ Δ) :
    Typed Δ (subst σ t) T := by
  induction d generalizing Δ σ with
  | var hx => exact h _ _ hx
  | zero => exact .zero
  | one => exact .one
  | lam _ ih => exact .lam (ih (underSubst_ok h))
  | app _ _ ihf ihx => exact .app (ihf h) (ihx h)

def replaceInnermost (argument : Term) : Nat → Term
  | 0 => argument
  | i + 1 => .var i

theorem beta_preserves (redex : Typed Γ (.app (.lam A body) argument) B) :
    Typed Γ (subst (replaceInnermost argument) body) B := by
  cases redex with
  | app fnTyping argTyping =>
    cases fnTyping with
    | lam bodyTyping =>
      apply subst_typed bodyTyping
      intro i X hx
      cases i with
      | zero =>
        have eq : A = X := Option.some.inj hx
        cases eq
        exact argTyping
      | succ i => exact .var hx

#print axioms beta_preserves

-- The Rust substitution walker carries the number of binders crossed.
-- Express that algorithm separately from simultaneous substitution above.
def shiftIndex (amount cutoff i : Nat) : Nat :=
  if cutoff ≤ i then i + amount else i

def shiftAt (amount cutoff : Nat) : Term → Term
  | .var i => .var (shiftIndex amount cutoff i)
  | .zero => .zero
  | .one => .one
  | .lam A b => .lam A (shiftAt amount (cutoff + 1) b)
  | .app g x => .app (shiftAt amount cutoff g) (shiftAt amount cutoff x)

theorem shift_renames (t : Term) (amount cutoff : Nat) :
    shiftAt amount cutoff t = rename (shiftIndex amount cutoff) t := by
  induction t generalizing cutoff with
  | var | zero | one => rfl
  | app _ _ ihf ihx => simp only [shiftAt, rename, ihf, ihx]
  | lam _ _ ih =>
    have h : shiftIndex amount (cutoff + 1) = underRename (shiftIndex amount cutoff) := by
      funext i
      cases i with
      | zero => simp [shiftIndex, underRename]
      | succ i =>
        simp only [shiftIndex, underRename, Nat.succ_le_succ_iff]
        split <;> omega
    simp only [shiftAt, rename, ih, h]

theorem rename_comp (t : Term) (g f : Nat → Nat) :
    rename g (rename f t) = rename (g ∘ f) t := by
  induction t generalizing g f with
  | var | zero | one => rfl
  | app _ _ ihf ihx => simp only [rename, ihf, ihx]
  | lam _ _ ih =>
    have h : underRename g ∘ underRename f = underRename (g ∘ f) := by
      funext i
      cases i <;> rfl
    simp only [rename, ih, h]

def replaceAt (arg : Term) (depth i : Nat) : Term :=
  if i = depth then shiftAt depth 0 arg else if depth < i then .var (i - 1) else .var i

def scopedSubst (arg : Term) (depth : Nat) : Term → Term
  | .var i => replaceAt arg depth i
  | .zero => .zero
  | .one => .one
  | .lam A b => .lam A (scopedSubst arg (depth + 1) b)
  | .app f x => .app (scopedSubst arg depth f) (scopedSubst arg depth x)

theorem replaceAt_under (arg : Term) (d : Nat) :
    replaceAt arg (d + 1) = underSubst (replaceAt arg d) := by
  funext i
  cases i with
  | zero => simp [replaceAt, underSubst]
  | succ i =>
    simp only [replaceAt, underSubst, Nat.succ.injEq, Nat.succ_lt_succ_iff]
    by_cases eq : i = d
    · simp only [ite_eq_left eq, shift_renames, rename_comp]
      congr 1
    · simp only [ite_eq_right eq]
      by_cases lt : d < i
      · simp only [ite_eq_left lt, rename, Term.var.injEq]
        omega
      · simp [lt, rename]

theorem scoped_substitutes (body arg : Term) (depth : Nat) :
    scopedSubst arg depth body = subst (replaceAt arg depth) body := by
  induction body generalizing depth with
  | var | zero | one => rfl
  | app _ _ ihf ihx => simp only [scopedSubst, subst, ihf, ihx]
  | lam _ _ ih => simp only [scopedSubst, subst, ih, replaceAt_under]

theorem rename_id (t : Term) : rename id t = t := by
  induction t with
  | var | zero | one => rfl
  | app _ _ ihf ihx => simp only [rename, ihf, ihx]
  | lam _ _ ih =>
    have h : underRename id = id := by funext i; cases i <;> rfl
    simp only [rename, h, ih]

theorem scoped_beta_preserves (redex : Typed Γ (.app (.lam A body) argument) B) :
    Typed Γ (scopedSubst argument 0 body) B := by
  have initial : replaceAt argument 0 = replaceInnermost argument := by
    funext i
    cases i with
    | zero =>
      have idShift : shiftIndex 0 0 = id := by funext j; simp [shiftIndex]
      simp [replaceAt, replaceInnermost, shift_renames, idShift, rename_id]
    | succ i => simp [replaceAt, replaceInnermost]
  rw [scoped_substitutes, initial]
  exact beta_preserves redex

#print axioms scoped_beta_preserves
end Omega.Simple
