import Dependent

namespace Omega.IotaFormation.Transport
open Omega.Dependent

-- A telescope stores each new domain in the scope of its predecessors.
inductive Tel (n : Nat) : Nat → Type where
  | nil : Tel n 0
  | snoc (prior : Tel n k) (domain : Tm (n+k)) : Tel n (k+1)

def Tel.context (Γ : Ctx n) : {k : Nat} → Tel n k → Ctx (n+k)
  | _, .nil => Γ
  | _, .snoc prior A => .ext (prior.context Γ) A

def bump (n : Nat) : (a : Nat) → Ren n (n+a)
  | 0 => id
  | a+1 => Fin.succ ∘ bump n a

def underN (ρ : Ren m n) : (c : Nat) → Ren (m+c) (n+c)
  | 0 => ρ
  | c+1 => upR (underN ρ c)

def Tel.map (ρ : Ren m n) : {k : Nat} → Tel m k → Tel n k
  | _, .nil => .nil
  | _, .snoc (k := k) xs A => .snoc (xs.map ρ) (ren (underN ρ k) A)

def shiftIndex (cutoff amount i : Nat) := if i < cutoff then i else i+amount

private theorem bump_val (n a : Nat) (i : Fin n) : (bump n a i).val = i.val + a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [bump, ih, Nat.add_assoc]

private theorem under_action (ρ : Ren m n) (c0 a : Nat)
    (act : ∀ i, (ρ i).val = shiftIndex c0 a i.val) (r : Nat) (i : Fin (m+r)) :
    (underN ρ r i).val = shiftIndex (r+c0) a i.val := by
  induction r with
  | zero => simpa [underN] using act i
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change 0 = shiftIndex (r+1+c0) a 0
      simp [shiftIndex, Nat.add_right_comm]
    · change (underN ρ r j).val + 1 = shiftIndex (r+1+c0) a (j.val+1)
      rw [ih]
      simp only [shiftIndex]
      split <;> split <;> omega

theorem index_insert (n a c : Nat) (i : Fin (n+c)) :
    (underN (bump n a) c i).val = shiftIndex c a i.val := by
  simpa using under_action (bump n a) 0 a (fun i => by simp [bump_val, shiftIndex]) c i

theorem index_two (n a j r b : Nat) (i : Fin ((n+j)+r)) :
    (underN (bump ((n+a)+j) b) r (underN (underN (bump n a) j) r i)).val =
      shiftIndex r b (shiftIndex (r+j) a i.val) := by
  rw [index_insert, under_action _ j a (index_insert n a j) r]

theorem index_first (n a j r : Nat) (i : Fin ((n+j)+r)) :
    (underN (underN (bump n a) j) r i).val = shiftIndex (r+j) a i.val :=
  under_action _ j a (index_insert n a j) r i

private theorem compose_typed {Γ : Ctx m} {Δ : Ctx n} {Θ : Ctx p}
    {ρ : Ren m n} {σ : Ren n p} (first : TypedRen Γ Δ ρ) (second : TypedRen Δ Θ σ) :
    TypedRen Γ Θ (σ ∘ ρ) := by
  intro i
  rw [Function.comp_apply, second, first, ren_ren]

private theorem rename_id (t : Tm n) : ren id t = t := by
  have up : ∀ n, upR (@id (Fin n)) = id := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i
  induction t <;> simp_all [ren]

theorem insert_base (Γ : Ctx n) (inserted : Tel n a) :
    TypedRen Γ (inserted.context Γ) (bump n a) := by
  induction inserted with
  | nil => exact fun i => (rename_id (Γ.get i)).symm
  | snoc xs A ih => exact compose_typed ih (fun _ => rfl : TypedRen _ (.ext (xs.context Γ) A) Fin.succ)

theorem retain {Γ : Ctx m} {Δ : Ctx n} {ρ : Ren m n} (h : TypedRen Γ Δ ρ) (retained : Tel m c) :
    TypedRen (retained.context Γ) ((retained.map ρ).context Δ) (underN ρ c) := by
  induction retained with
  | nil => exact h
  | snoc xs A ih => exact ih.under A

theorem single_ren (Γ : Ctx n) (inserted : Tel n a) (retained : Tel n c) :
    TypedRen (retained.context Γ) ((retained.map (bump n a)).context (inserted.context Γ))
      (underN (bump n a) c) :=
  retain (insert_base Γ inserted) retained

theorem single_typed (Γ : Ctx n) (inserted : Tel n a) (retained : Tel n c)
    (typed : HasType u (retained.context Γ) t A) :
    HasType u ((retained.map (bump n a)).context (inserted.context Γ))
      (ren (underN (bump n a) c) t) (ren (underN (bump n a) c) A) :=
  rename_typed typed _ _ (single_ren Γ inserted retained)

-- First insert below the previous fields and retained recursive binders.
-- Then insert the later fields/hypotheses below only the recursive binders.
def twoRen (n a j r b : Nat) : Ren ((n+j)+r) ((((n+a)+j)+b)+r) :=
  underN (bump ((n+a)+j) b) r ∘ underN (underN (bump n a) j) r

def target (Γ : Ctx n) (ins : Tel n a) (fields : Tel n j)
    (args : Tel (n+j) r) (after : Tel ((n+a)+j) b) : Ctx ((((n+a)+j)+b)+r) :=
  let movedFields := (fields.map (bump n a)).context (ins.context Γ)
  let movedArgs := args.map (underN (bump n a) j)
  (movedArgs.map (bump ((n+a)+j) b)).context (after.context movedFields)

theorem two_ren (Γ : Ctx n) (ins : Tel n a) (fields : Tel n j)
    (args : Tel (n+j) r) (after : Tel ((n+a)+j) b) :
    TypedRen (args.context (fields.context Γ)) (target Γ ins fields args after) (twoRen n a j r b) := by
  exact compose_typed (retain (single_ren Γ ins fields) args)
    (single_ren ((fields.map (bump n a)).context (ins.context Γ)) after (args.map (underN (bump n a) j)))

theorem two_typed (Γ : Ctx n) (ins : Tel n a) (fields : Tel n j)
    (args : Tel (n+j) r) (after : Tel ((n+a)+j) b)
    (typed : HasType u (args.context (fields.context Γ)) t A) :
    HasType u (target Γ ins fields args after) (ren (twoRen n a j r b) t) (ren (twoRen n a j r b) A) :=
  rename_typed typed _ _ (two_ren Γ ins fields args after)

-- A separate implementation may supply its renaming by its variable action.
-- Extensionality identifies it with the renaming derived from the contexts.
theorem single_from_indices (Γ : Ctx n) (ins : Tel n a) (keep : Tel n c)
    (ρ : Ren (n+c) ((n+a)+c)) (action : ∀ i, (ρ i).val = shiftIndex c a i.val)
    (typed : HasType u (keep.context Γ) t A) :
    HasType u ((keep.map (bump n a)).context (ins.context Γ)) (ren ρ t) (ren ρ A) := by
  have eq : ρ = underN (bump n a) c := funext fun i => Fin.ext ((action i).trans (index_insert n a c i).symm)
  exact eq ▸ single_typed Γ ins keep typed

theorem two_from_indices (Γ : Ctx n) (ins : Tel n a) (fields : Tel n j)
    (args : Tel (n+j) r) (after : Tel ((n+a)+j) b)
    (ρ : Ren ((n+j)+r) ((((n+a)+j)+b)+r))
    (action : ∀ i, (ρ i).val = shiftIndex r b (shiftIndex (r+j) a i.val))
    (typed : HasType u (args.context (fields.context Γ)) t A) :
    HasType u (target Γ ins fields args after) (ren ρ t) (ren ρ A) := by
  have eq : ρ = twoRen n a j r b := funext fun i => Fin.ext ((action i).trans (index_two n a j r b i).symm)
  exact eq ▸ two_typed Γ ins fields args after typed

-- In X : Type, x : X, insert an element of X below x.
-- The retained binder still denotes x, and its type now refers across both binders.
theorem retained_dependency :
    HasType 0 (.ext (.ext (.ext .empty (.univ .relevant (.lit 0))) (.var 0)) (.var 1))
      (.var 0) (.var 2) := by
  let Γ := Ctx.ext .empty (.univ .relevant (.lit 0))
  let xs : Tel 1 1 := .snoc .nil (.var 0)
  have typed : HasType 0 (xs.context Γ) (.var 0) (.var 1) := .var 0
  exact single_typed Γ xs xs typed

-- The judgment also supports open contexts. For callers requiring a formed
-- signature, every telescope domain carries its ordinary sort derivation.
def Tel.Formed (u : Nat) (Γ : Ctx n) : {k : Nat} → Tel n k → Prop
  | _, .nil => True
  | _, .snoc xs A => xs.Formed u Γ ∧ ∃ kind level, HasType u (xs.context Γ) A (.univ kind level)

theorem formed_context {Γ : Ctx n} (hΓ : WellFormed u Γ) (xs : Tel n k) (h : xs.Formed u Γ) :
    WellFormed u (xs.context Γ) := by
  induction xs with
  | nil => exact hΓ
  | snoc xs A ih =>
    obtain ⟨prior,_,_,domain⟩ := h
    exact .ext (ih prior) domain

theorem formed_map {Γ : Ctx m} {Δ : Ctx n} {ρ : Ren m n} (h : TypedRen Γ Δ ρ)
    (xs : Tel m k) (formed : xs.Formed u Γ) :
    (xs.map ρ).Formed u Δ := by
  induction xs with
  | nil => trivial
  | snoc xs A ih =>
    obtain ⟨prior,kind,level,domain⟩ := formed
    exact ⟨ih prior, kind, level, rename_typed domain _ _ (retain h xs)⟩

theorem target_formed {Γ : Ctx n} (hΓ : WellFormed u Γ) (ins : Tel n a) (fields : Tel n j)
    (args : Tel (n+j) r) (after : Tel ((n+a)+j) b)
    (insOk : ins.Formed u Γ) (fieldsOk : fields.Formed u Γ)
    (argsOk : args.Formed u (fields.context Γ))
    (afterOk : after.Formed u ((fields.map (bump n a)).context (ins.context Γ))) :
    WellFormed u (target Γ ins fields args after) := by
  exact formed_context (formed_context (formed_context (formed_context hΓ ins insOk) _
    (formed_map (insert_base Γ ins) fields fieldsOk)) after afterOk) _
    (formed_map (insert_base _ after) _ (formed_map (single_ren Γ ins fields) args argsOk))

#print axioms index_insert
#print axioms index_two
#print axioms single_ren
#print axioms single_typed
#print axioms two_ren
#print axioms two_typed
#print axioms target_formed
#print axioms single_from_indices
#print axioms two_from_indices
#print axioms retained_dependency
end Omega.IotaFormation.Transport
