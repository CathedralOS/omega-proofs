import Transport
import Under

namespace Omega.IotaFormation.TemplateAgreement
open Omega.Dependent Omega.IotaFormation.Transport
open Omega.Telescope (Args simultaneous)
open Omega.IotaUnder (liftSub runUnder under_exact)

-- Values in every block live in the receiving context. The rightmost snoc
-- entry supplies variable zero; no distinctness or closedness is required.
def extend (base : Sub n m) : {k : Nat} → Args m k → Sub (n+k) m
  | _, .empty => base
  | _, .snoc xs x => Fin.cases x (extend base xs)

theorem skip (base : Sub n m) (xs : Args m k) : extend base xs ∘ bump n k = base := by
  induction xs with
  | empty => rfl
  | snoc xs x ih => exact ih

theorem keep {ρ : Ren n p} {s : Sub n m} {t : Sub p m}
    (agree : t ∘ ρ = s) (fields : Args m j) :
    extend t fields ∘ underN ρ j = extend s fields := by
  induction fields with
  | empty => exact agree
  | snoc fields x ih =>
    funext i
    exact Fin.cases rfl (fun j => congrFun ih j) i

theorem protect {ρ : Ren n p} {s : Sub n m} {t : Sub p m}
    (agree : t ∘ ρ = s) (r : Nat) :
    liftSub t r ∘ underN ρ r = liftSub s r := by
  induction r with
  | zero => exact agree
  | succ r ih =>
    funext i
    exact Fin.cases rfl (fun j => congrArg wk (congrFun ih j)) i

theorem ordinary_slots (base : Sub n m) (extra : Args m a) (fields : Args m j) :
    extend (extend base extra) fields ∘ underN (bump n a) j = extend base fields :=
  keep (skip base extra) fields

theorem recursive_slots (base : Sub n m) (extra : Args m a) (fields : Args m j)
    (later : Args m b) (r : Nat) :
    liftSub (extend (extend (extend base extra) fields) later) r ∘ twoRen n a j r b =
      liftSub (extend base fields) r := by
  have first := protect (ordinary_slots base extra fields) r
  have second := protect (skip (extend (extend base extra) fields) later) r
  funext i
  exact (congrFun second (underN (underN (bump n a) j) r i)).trans (congrFun first i)

theorem ordinary_template (base : Sub n m) (extra : Args m a) (fields : Args m j)
    (t : Tm (n+j)) :
    sub (extend (extend base extra) fields) (ren (underN (bump n a) j) t) =
      sub (extend base fields) t := by
  rw [sub_ren, ordinary_slots]

theorem recursive_template (base : Sub n m) (extra : Args m a) (fields : Args m j)
    (later : Args m b) (r : Nat) (t : Tm ((n+j)+r)) :
    sub (liftSub (extend (extend (extend base extra) fields) later) r)
      (ren (twoRen n a j r b) t) = sub (liftSub (extend base fields) r) t := by
  rw [sub_ren, recursive_slots]

-- A packed vector tracks the associativity of scope lengths when blocks are
-- appended separately. Its order map preserves every numeric de Bruijn index.
structure Packed (m n : Nat) where
  count : Nat
  values : Args m count
  order : Ren n (m+count)

def pack (xs : Args m p) : Packed m (m+p) := ⟨p,xs,id⟩
def Packed.append (v : Packed m n) : {k : Nat} → Args m k → Packed m (n+k)
  | _, .empty => v
  | _, .snoc xs x =>
    let prior := v.append xs
    ⟨prior.count+1, .snoc prior.values x, upR prior.order⟩

def Packed.lookup (v : Packed m n) : Sub n m := simultaneous v.values ∘ v.order

theorem append_indices (v : Packed m n) (identity : ∀ i, (v.order i).val = i.val)
    (xs : Args m k) (i : Fin (n+k)) : ((v.append xs).order i).val = i.val := by
  induction xs with
  | empty => exact identity i
  | snoc xs x ih => exact Fin.cases rfl (fun j => congrArg Nat.succ (ih j)) i

theorem append_lookup (v : Packed m n) (xs : Args m k) : (v.append xs).lookup = extend v.lookup xs := by
  induction xs with
  | empty => rfl
  | snoc xs x ih =>
    funext i
    exact Fin.cases rfl (fun j => congrFun ih j) i

def Packed.instantiateUnder (v : Packed m n) (dummy : ∀ {k}, Tm k) (r : Nat)
    (t : Tm (n+r)) : Option (Tm (m+r)) :=
  runUnder dummy v.values r (ren (underN v.order r) t)

theorem packed_under (v : Packed m n) (dummy : ∀ {k}, Tm k) (r : Nat) (t : Tm (n+r)) :
    v.instantiateUnder dummy r t = some (sub (liftSub v.lookup r) t) := by
  unfold Packed.instantiateUnder
  rw [under_exact, sub_ren, protect (rfl : simultaneous v.values ∘ v.order = v.lookup)]
  rfl

-- Both sides execute the checked instantiate_under model. Independent caller
-- values may contain free variables. Index templates use r local binders and
-- argument domains use the number of binders preceding that domain. The
-- input is the same scoped template after any universe instantiation. The
-- equalities here depend on no universe valuation or arena lookup. Applying
-- them to two handles requires identifying both decoded, leveled templates.
theorem recursive_under (dummy : ∀ {k}, Tm k) (params : Args m p) (extra : Args m a)
    (fields : Args m j) (later : Args m b) (r : Nat) (t : Tm (((m+p)+j)+r)) :
    ((((pack params).append extra).append fields).append later).instantiateUnder dummy r
      (ren (twoRen (m+p) a j r b) t) =
    ((pack params).append fields).instantiateUnder dummy r t := by
  simp only [packed_under, append_lookup, recursive_template]

theorem ordinary_under (dummy : ∀ {k}, Tm k) (params : Args m p) (extra : Args m a)
    (fields : Args m j) (t : Tm ((m+p)+j)) :
    (((pack params).append extra).append fields).instantiateUnder dummy 0
      (ren (underN (bump (m+p) a) j) t) =
    ((pack params).append fields).instantiateUnder dummy 0 t := by
  simp only [packed_under, append_lookup, liftSub, ordinary_template]

-- Templates whose only free slots are the parameters and preceding fields
-- may still receive open values from a larger caller. This embeds the
-- template under its own binders without giving it access to that caller.
def noVars : Ren 0 m := Fin.elim0
def noValues : Sub 0 m := Fin.elim0
def embedTemplate (m p j r : Nat) : Ren (((0+p)+j)+r) (((m+p)+j)+r) :=
  underN (underN (underN noVars p) j) r

private theorem simultaneous_extend (xs : Args m p) :
    simultaneous xs = extend (@Tm.var m) xs := by
  induction xs with
  | empty => rfl
  | snoc xs x ih =>
    funext i
    exact Fin.cases rfl (fun j => congrFun ih j) i

theorem closed_template (dummy : ∀ {k}, Tm k) (params : Args m p) (extra : Args m a)
    (fields : Args m j) (later : Args m b) (r : Nat) (t : Tm (((0+p)+j)+r)) :
    ((((pack params).append extra).append fields).append later).instantiateUnder dummy r
      (ren (twoRen (m+p) a j r b) (ren (embedTemplate m p j r) t)) =
      some (sub (liftSub (extend (extend noValues params) fields) r) t) := by
  rw [recursive_under, packed_under, sub_ren, append_lookup]
  have empty : @Tm.var m ∘ noVars = noValues := funext (fun i => Fin.elim0 i)
  have hp : (pack params).lookup ∘ underN noVars p = extend noValues params := by
    change simultaneous params ∘ underN noVars p = _
    rw [simultaneous_extend]
    exact keep empty params
  exact congrArg (fun f => some (sub f t)) (protect (keep hp fields) r)

private abbrev oneArg (t : Tm 1) : Args 1 1 := .snoc .empty t
private abbrev extraValue : Tm 1 := .univ .strict (.lit 3)
private abbrev ambient : Sub 1 1 := Tm.var
private abbrev localExample : Tm ((1+1)+1) := .app (.var 1) (.var 0)

-- The open field value is lifted across local variable 0. Exchanging that
-- retained field with an inserted value changes the result observably.
theorem swapped_field_changes :
    let compiled := ren (twoRen 1 1 1 1 1) localExample
    let correct := extend (extend (extend ambient (oneArg extraValue)) (oneArg (.var 0))) (oneArg extraValue)
    let swapped := extend (extend (extend ambient (oneArg (.var 0))) (oneArg extraValue)) (oneArg extraValue)
    sub (liftSub correct 1) compiled = .app (.var 1) (.var 0) ∧
    sub (liftSub swapped 1) compiled ≠ .app (.var 1) (.var 0) := by
  exact ⟨rfl, fun h => nomatch h⟩

#print axioms ordinary_slots
#print axioms recursive_slots
#print axioms ordinary_template
#print axioms recursive_template
#print axioms append_indices
#print axioms append_lookup
#print axioms packed_under
#print axioms recursive_under
#print axioms ordinary_under
#print axioms closed_template
#print axioms swapped_field_changes
end Omega.IotaFormation.TemplateAgreement
