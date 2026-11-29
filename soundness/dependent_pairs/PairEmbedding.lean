import PairRules

namespace Omega.DependentPairs.Embedding
open Omega.Dependent Omega.IndexTyping Omega.FormationTyping Declarative

-- The original derivations remain available in the extended source syntax.
-- Embedding commutes with binder substitution before any interpretation.
def term : Tm n → Term n
  | .var i => .var i
  | .univ k l => .univ k l
  | .pi a b => .pi (term a) (term b)
  | .lam a b => .lam (term a) (term b)
  | .app a b => .app (term a) (term b)

theorem recover (t : Tm n) : (term t).model = t := by
  induction t <;> simp only [term,Term.model, *]

private theorem rename (t : Tm m) (r : Ren m n) : term (ren r t) = (term t).rename r := by
  induction t generalizing n <;> simp only [ren,term,Term.rename, *]

private theorem substitute (t : Tm m) (s : Sub m n) : term (sub s t) = (term t).instantiate (term ∘ s) := by
  have up {m n} (s : Sub m n) : term ∘ upS s = lift (term ∘ s) := by
    funext i
    exact Fin.cases rfl (fun j => rename (s j) Fin.succ) i
  induction t generalizing n <;> simp only [sub,term,Term.instantiate,Function.comp_apply, *]

private theorem plug_eq (b : Tm (n+1)) (x : Tm n) : term (plug x b) = (term b).atArg (term x) := by
  rw [plug,substitute,Term.atArg]
  congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem beta (e : ParamAgreement.Beta a b) : Ordinary (term a) (term b) := by
  induction e with
  | refl => exact .refl
  | symm _ p => exact .symm p
  | trans _ _ p q => exact .trans p q
  | contract => rw [plug_eq]; exact .beta
  | pi _ _ p q => exact .pi p q
  | lam _ _ p q => exact .lam p q
  | app _ _ p q => exact .app p q

private theorem ordinary (e : Equal a b) : Ordinary (term a) (term b) := by
  induction e with
  | beta e => exact beta e
  | level e => exact .level e
  | symm _ p => exact .symm p
  | trans _ _ p q => exact .trans p q
  | pi _ _ p q => exact .pi p q
  | lam _ _ p q => exact .lam p q
  | app _ _ p q => exact .app p q

def context : Ctx n → Context n
  | .empty => .empty
  | .ext Γ A => .ext (context Γ) (term A)

private theorem get (Γ : Ctx n) (i : Fin n) : term (Γ.get i) = (context Γ).get i := by
  induction Γ with
  | empty => exact i.elim0
  | ext Γ A ih => exact Fin.cases (rename A _) (fun j => (rename (Γ.get j) _).trans (congrArg Term.weaken (ih j))) i

def judgment (u : Nat) (Γ : Ctx n) : Contextual.Claim n → Prop
  | .typing a T => DependentPairs.Derives u (context Γ) (term a) (term a) (term T)
  | .conversion a b T => DependentPairs.Derives u (context Γ) (term a) (term b) (term T)

theorem of_core (d : DependentRules.Derivation u Γ q) : judgment u Γ q := by
  induction d with
  | var i => simp only [judgment,get]; exact .var i
  | sort h => exact .sort h
  | pi _ _ a b => exact .pi a b
  | lam _ _ _ a b t | lambdaEq _ _ _ a b t => exact .lam a b t
  | app _ _ f a => simp only [judgment,term,plug_eq]; exact .app f a
  | appEq _ _ _ _ f a _ _ => simp only [judgment,term,plug_eq]; exact .app f a
  | coreConvert _ h _ a b | atType _ h _ a b => exact .coreConvert a (ordinary h) b
  | convert _ _ _ a e t | transportEq _ _ _ a e t => exact .convert a e t
  | coreEq _ _ h a b => exact .ordinary a b (ordinary h)
  | strict _ _ _ t a b => exact .strict t a b
  | eta _ _ _ f _ _ => simp only [judgment,FunctionEta.freshApp,term,wk,rename]; exact .eta f
  | symm _ a => exact .symm a
  | trans _ _ a b => exact .trans a b

#print axioms recover
#print axioms of_core
end Omega.DependentPairs.Embedding
