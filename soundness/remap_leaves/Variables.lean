import Dependent

namespace Omega.Remap
open Omega.Dependent

-- Arena syntax in the dependent fragment, with ordinary de Bruijn indices.
inductive Raw where
  | var (i : Nat) | univ (k : Kind) (l : Level)
  | pi (A B : Raw) | lam (A t : Raw) | app (f a : Raw)

def erase : Tm n → Raw
  | .var i => .var i.val
  | .univ k l => .univ k l
  | .pi A B => .pi (erase A) (erase B)
  | .lam A t => .lam (erase A) (erase t)
  | .app f a => .app (erase f) (erase a)

def shiftedIndex (d k i : Nat) := if i < d then i else i + k

def shift (d k : Nat) : Raw → Raw
  | .var i => .var (shiftedIndex d k i)
  | .univ c l => .univ c l
  | .pi A B => .pi (shift d k A) (shift (d+1) k B)
  | .lam A t => .lam (shift d k A) (shift (d+1) k t)
  | .app f a => .app (shift d k f) (shift d k a)

def replaceVar (d : Nat) (a : Raw) (i : Nat) : Raw :=
  if i = d then shift 0 d a else if d < i then .var (i-1) else .var i

def replace (d : Nat) (a : Raw) : Raw → Raw
  | .var i => replaceVar d a i
  | .univ c l => .univ c l
  | .pi A B => .pi (replace d a A) (replace (d+1) a B)
  | .lam A t => .lam (replace d a A) (replace (d+1) a t)
  | .app f x => .app (replace d a f) (replace d a x)

private theorem shifted_succ (d k i : Nat) :
    shiftedIndex (d+1) k (i+1) = shiftedIndex d k i + 1 := by
  unfold shiftedIndex
  split <;> split <;> omega

private theorem lift_ren (r : Ren m n) (d k : Nat)
    (h : ∀ i, (r i).val = shiftedIndex d k i.val) :
    ∀ i, (upR r i).val = shiftedIndex (d+1) k i.val := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [upR, shiftedIndex]
  · change (r j).val + 1 = shiftedIndex (d+1) k (j.val+1)
    rw [h, shifted_succ]

private theorem binary_congr (f : α → β → γ) (hx : x = x') (hy : y = y') : f x y = f x' y' := by
  cases hx
  cases hy
  rfl

theorem erase_shift (t : Tm m) (r : Ren m n) (d k : Nat)
    (h : ∀ i, (r i).val = shiftedIndex d k i.val) :
    erase (ren r t) = shift d k (erase t) := by
  induction t generalizing n d with
  | var i => exact congrArg Raw.var (h i)
  | univ => rfl
  | pi _ _ ia ib => exact binary_congr Raw.pi (ia _ _ h) (ib _ _ (lift_ren r d k h))
  | lam _ _ ia it => exact binary_congr Raw.lam (ia _ _ h) (it _ _ (lift_ren r d k h))
  | app _ _ ifn ia => exact binary_congr Raw.app (ifn _ _ h) (ia _ _ h)

private theorem shift_add (t : Raw) (d k j : Nat) :
    shift d j (shift d k t) = shift d (k+j) t := by
  induction t generalizing d with
  | var i =>
    simp only [shift, shiftedIndex, Raw.var.injEq]
    repeat' split
    all_goals omega
  | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp only [shift, ia, ib]

private theorem shift_zero (t : Raw) (d : Nat) : shift d 0 t = t := by
  induction t generalizing d with
  | var i => simp [shift, shiftedIndex]
  | univ => rfl
  | pi _ _ ia ib | lam _ _ ia ib | app _ _ ia ib => simp [shift, ia, ib]

private theorem replace_succ (d i : Nat) (a : Raw) :
    replaceVar (d+1) a (i+1) = shift 0 1 (replaceVar d a i) := by
  by_cases eq : i = d
  · subst i
    simp [replaceVar, shift_add]
  · by_cases gt : d < i
    · simp [replaceVar, eq, gt, shift, shiftedIndex]
      omega
    · simp [replaceVar, eq, gt, shift, shiftedIndex]

private theorem lift_sub (s : Sub m n) (d : Nat) (a : Raw)
    (h : ∀ i, erase (s i) = replaceVar d a i.val) :
    ∀ i, erase (upS s i) = replaceVar (d+1) a i.val := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Raw.var 0 = replaceVar (d+1) a 0
    unfold replaceVar
    rw [ite_eq_right (Nat.zero_ne_add_one d), ite_eq_right (Nat.not_lt_zero _)]
  · change erase (ren Fin.succ (s j)) = replaceVar (d+1) a (j.val+1)
    have nextIndex (i : Fin n) : i.succ.val = shiftedIndex 0 1 i.val := by
      unfold shiftedIndex
      rw [ite_eq_right (Nat.not_lt_zero _)]
      rfl
    exact (erase_shift (s j) Fin.succ 0 1 nextIndex).trans
      ((congrArg (shift 0 1) (h j)).trans (replace_succ d j.val a).symm)

theorem erase_substitution (t : Tm m) (s : Sub m n) (d : Nat) (a : Raw)
    (h : ∀ i, erase (s i) = replaceVar d a i.val) :
    erase (sub s t) = replace d a (erase t) := by
  induction t generalizing n d with
  | var i => exact h i
  | univ => rfl
  | pi _ _ ia ib => exact binary_congr Raw.pi (ia _ _ h) (ib _ _ (lift_sub s d a h))
  | lam _ _ ia it => exact binary_congr Raw.lam (ia _ _ h) (it _ _ (lift_sub s d a h))
  | app _ _ ifn ia => exact binary_congr Raw.app (ifn _ _ h) (ia _ _ h)

theorem erase_plug (a : Tm n) (body : Tm (n+1)) :
    erase (plug a body) = replace 0 (erase a) (erase body) := by
  apply erase_substitution
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [one, replaceVar, shift_zero]
  · simp [one, erase, replaceVar]

-- The raw equations apply to the result type as well as to the body.
theorem raw_beta_preservation (wf : WellFormed u Γ) (dom : HasType u Γ A (.univ kd i))
    (cod : HasType u (.ext Γ A) B (.univ kc j)) (body : HasType u (.ext Γ A) t B)
    (arg : HasType u Γ a A) :
    ∃ reduct resultType, erase reduct = replace 0 (erase a) (erase t) ∧
      erase resultType = replace 0 (erase a) (erase B) ∧ HasType u Γ reduct resultType :=
  ⟨plug a t, plug a B, erase_plug a t, erase_plug a B, (beta_preservation wf dom cod body arg).2⟩

-- An open argument stays outside the intervening lambda after substitution.
theorem nested_open_argument :
    replace 0 (.var 0) (.lam (.var 0) (.var 1)) = .lam (.var 0) (.var 1) := rfl

#print axioms erase_shift
#print axioms erase_substitution
#print axioms erase_plug
#print axioms raw_beta_preservation
#print axioms nested_open_argument
end Omega.Remap
