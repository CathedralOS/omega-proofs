import PiEquality

namespace Omega.FormationTyping.ProductSelector
open Omega.Dependent Omega.IndexTyping Omega.FormationLevels Declarative

-- No object-language eliminator inspects a Pi node. Replacing every Pi by
-- the same closed sort commutes with the reduction and universe-equality rules.
private def erase : Tm n → Tm n
  | .var i => .var i
  | .univ k l => .univ k l
  | .pi .. => .univ .relevant (.lit 0)
  | .lam A b => .lam (erase A) (erase b)
  | .app f a => .app (erase f) (erase a)

private theorem rename (t : Tm m) (r : Ren m n) : erase (ren r t) = ren r (erase t) := by
  induction t generalizing n with
  | var | univ | pi => rfl
  | lam _ _ a b | app _ _ a b => simp only [ren,erase,a,b]

private theorem lift (s : Sub m n) : erase ∘ upS s = upS (erase ∘ s) := by
  funext i
  exact Fin.cases rfl (fun j => rename (s j) Fin.succ) i

private theorem substitute (t : Tm m) (s : Sub m n) : erase (sub s t) = sub (erase ∘ s) (erase t) := by
  induction t generalizing n with
  | var | univ | pi => rfl
  | lam _ _ a b => simp only [sub,erase,a,b,lift]
  | app _ _ a b => simp only [sub,erase,a,b]

private theorem apply_one (t : Tm n) : erase ∘ one t = one (erase t) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem beta (e : ParamAgreement.Beta t v) : ParamAgreement.Beta (erase t) (erase v) := by
  induction e with
  | refl | pi => exact .refl
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | contract => simp only [plug,substitute,apply_one]; exact .contract
  | lam _ _ a b => exact .lam a b
  | app _ _ a b => exact .app a b

private theorem preserve (e : Equal t v) : Equal (erase t) (erase v) := by
  induction e with
  | beta h => exact .beta (beta h)
  | level h => exact .level h
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | pi => exact .beta .refl
  | lam _ _ a b => exact .lam a b
  | app _ _ a b => exact .app a b

-- This rules out recovering domain equality by applying the same definable
-- selector on both sides and computing. Its own typing is unrestricted.
theorem cannot_inspect_products {A R : Tm n} {B S : Tm (n+1)} (f : Tm n)
    (left : Equal (.app f (.pi A B)) (.univ k l))
    (right : Equal (.app f (.pi R S)) (.univ h m)) : k = h ∧ ∀ ρ, denote ρ l = denote ρ m :=
  PiEquality.univ_injective ((preserve left).symm.trans (preserve right))

private abbrev small (k : Kind) : Tm n := .univ k (.lit 0)

theorem no_domain_selector (f : Tm n) :
    ¬ (Equal (.app f (.pi (small .strict) (small .relevant))) (small .strict) ∧
       Equal (.app f (.pi (small .relevant) (small .relevant))) (small .relevant)) := by
  rintro ⟨l,r⟩
  cases (cannot_inspect_products f l r).1

theorem no_constant_codomain_selector (f : Tm n) :
    ¬ (Equal (.app f (.pi (small .relevant) (small .strict))) (small .strict) ∧
       Equal (.app f (.pi (small .relevant) (small .relevant))) (small .relevant)) := by
  rintro ⟨l,r⟩
  cases (cannot_inspect_products f l r).1

theorem example_products_formed (a b : Kind) :
    Derives 0 .empty (.pi (small a) (small b)) (.univ .relevant (.join (.next (.lit 0)) (.next (.lit 0)))) :=
  .pi (.sort trivial) (.sort trivial)

#print axioms cannot_inspect_products
#print axioms no_domain_selector
#print axioms no_constant_codomain_selector
#print axioms example_products_formed
end Omega.FormationTyping.ProductSelector
