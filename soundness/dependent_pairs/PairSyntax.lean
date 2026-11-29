import PairInterpretation

namespace Omega.DependentPairs
open Omega.Dependent Omega.Consistency Omega.FormationTyping Declarative

-- Sums, values and projections are distinct source constructors. Their
-- untyped model uses a rigid sum code and ordinary beta-reducing pairs.
inductive Term : Nat → Type where
  | var (i : Fin n) : Term n
  | univ (kind : Kind) (level : Level) : Term n
  | pi (domain : Term n) (body : Term (n+1)) : Term n
  | lam (domain : Term n) (body : Term (n+1)) : Term n
  | app (fn arg : Term n) : Term n
  | sigma (domain : Term n) (body : Term (n+1)) : Term n
  | pair (first second : Term n) : Term n
  | fst (p : Term n) : Term n
  | snd (p : Term n) : Term n

def Term.model : Term n → Tm n
  | .var i => .var i
  | .univ k l => .univ k l
  | .pi A B => .pi A.model B.model
  | .lam A t => .lam A.model t.model
  | .app f a => .app f.model a.model
  | .sigma A B => PairTerms.sum A.model B.model
  | .pair x y => PairTerms.pair x.model y.model
  | .fst p => PairTerms.field false p.model
  | .snd p => PairTerms.field true p.model

def Term.rename (r : Ren m n) : Term m → Term n
  | .var i => .var (r i)
  | .univ k l => .univ k l
  | .pi A B => .pi (A.rename r) (B.rename (upR r))
  | .lam A t => .lam (A.rename r) (t.rename (upR r))
  | .app f a => .app (f.rename r) (a.rename r)
  | .sigma A B => .sigma (A.rename r) (B.rename (upR r))
  | .pair x y => .pair (x.rename r) (y.rename r)
  | .fst p => .fst (p.rename r)
  | .snd p => .snd (p.rename r)

private theorem pair_ren (r : Ren m n) (a b : Tm m) :
    ren r (PairTerms.pair a b) = PairTerms.pair (ren r a) (ren r b) := by
  simp only [PairTerms.pair,PairTerms.marker,ren,wk,ren_ren]; rfl

theorem Term.model_rename (t : Term m) (r : Ren m n) : (t.rename r).model = ren r t.model := by
  induction t generalizing n with
  | var | univ => rfl
  | pi _ _ a b | lam _ _ a b | app _ _ a b | sigma _ _ a b | pair _ _ a b =>
    simp only [rename,model,ren,PairTerms.sum,pair_ren,a,b,PairTerms.marker]
  | fst _ ih | snd _ ih => simp only [rename,model,PairTerms.field,PairTerms.selector,PairTerms.marker,ren,ih]; rfl

abbrev Term.weaken (t : Term n) := t.rename Fin.succ
abbrev Assignment (m n : Nat) := Fin m → Term n
def lift (s : Assignment m n) : Assignment (m+1) (n+1) := Fin.cases (.var 0) (fun i => (s i).weaken)

def Term.instantiate (s : Assignment m n) : Term m → Term n
  | .var i => s i
  | .univ k l => .univ k l
  | .pi A B => .pi (A.instantiate s) (B.instantiate (lift s))
  | .lam A t => .lam (A.instantiate s) (t.instantiate (lift s))
  | .app f a => .app (f.instantiate s) (a.instantiate s)
  | .sigma A B => .sigma (A.instantiate s) (B.instantiate (lift s))
  | .pair x y => .pair (x.instantiate s) (y.instantiate s)
  | .fst p => .fst (p.instantiate s)
  | .snd p => .snd (p.instantiate s)

theorem Term.model_instantiate (t : Term m) (s : Assignment m n) :
    (t.instantiate s).model = sub (Term.model ∘ s) t.model := by
  have up {m n} (s : Assignment m n) : Term.model ∘ lift s = upS (Term.model ∘ s) := by
    funext i; exact Fin.cases rfl (fun j => (s j).model_rename _) i
  induction t generalizing n with
  | var | univ => rfl
  | pi _ _ a b | lam _ _ a b | app _ _ a b | sigma _ _ a b | pair _ _ a b =>
    simp only [instantiate,model,PairTerms.sum_sub,PairTerms.pair_sub,sub,a,b,up]
  | fst _ ih | snd _ ih => simp only [instantiate,model,PairTerms.field_sub,ih]

def Term.atArg (body : Term (n+1)) (arg : Term n) := body.instantiate (Fin.cases arg Term.var)
theorem Term.model_atArg (body : Term (n+1)) (arg : Term n) :
    (body.atArg arg).model = plug arg.model body.model := by
  rw [atArg,model_instantiate]
  congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i

inductive Context : Nat → Type where
  | empty : Context 0
  | ext (Γ : Context n) (A : Term n) : Context (n+1)

def Context.get : Context n → Fin n → Term n
  | .empty,i => i.elim0
  | .ext Γ A,i => Fin.cases A.weaken (fun j => (Γ.get j).weaken) i

def Context.model : Context n → Ctx n
  | .empty => .empty
  | .ext Γ A => .ext Γ.model A.model

theorem Context.model_get (Γ : Context n) (i : Fin n) : (Γ.get i).model = Γ.model.get i := by
  induction Γ with
  | empty => exact i.elim0
  | ext Γ A ih =>
    refine Fin.cases (A.model_rename _) (fun j => ?_) i
    exact ((Γ.get j).model_rename _).trans (congrArg wk (ih j))

-- Ordinary source computation and congruence exclude typed eta and strict
-- irrelevance. The extended typing judgment supplies those at a checked type.
inductive Ordinary : Term n → Term n → Prop where
  | refl : Ordinary t t
  | symm : Ordinary a b → Ordinary b a
  | trans : Ordinary a b → Ordinary b c → Ordinary a c
  | level : (∀ ρ, Omega.FormationLevels.denote ρ i = Omega.FormationLevels.denote ρ j) → Ordinary (.univ k i) (.univ k j)
  | beta : Ordinary (.app (.lam A b) x) (b.atArg x)
  | first : Ordinary (.fst (.pair a b)) a
  | second : Ordinary (.snd (.pair a b)) b
  | pi : Ordinary a c → Ordinary b d → Ordinary (.pi a b) (.pi c d)
  | sigma : Ordinary a c → Ordinary b d → Ordinary (.sigma a b) (.sigma c d)
  | lam : Ordinary a c → Ordinary b d → Ordinary (.lam a b) (.lam c d)
  | app : Ordinary a c → Ordinary b d → Ordinary (.app a b) (.app c d)
  | pair : Ordinary a c → Ordinary b d → Ordinary (.pair a b) (.pair c d)
  | fst : Ordinary a b → Ordinary (.fst a) (.fst b)
  | snd : Ordinary a b → Ordinary (.snd a) (.snd b)

theorem Ordinary.model (e : Ordinary t v) : Equal t.model v.model := by
  induction e with
  | refl => exact .beta .refl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | level h => exact .level h
  | beta => rw [Term.model_atArg]; exact .beta .contract
  | first => exact PairTerms.project false _ _
  | second => exact PairTerms.project true _ _
  | pi _ _ a b => exact .pi a b
  | sigma _ _ a b => exact .app (.pi a b) (.beta .refl)
  | lam _ _ a b => exact .lam a b
  | app _ _ a b => exact .app a b
  | pair _ _ a b => exact .lam (.beta .refl) (.app (.app (.beta .refl) (a.rename Fin.succ)) (b.rename Fin.succ))
  | fst _ ih | snd _ ih => exact .app ih (.beta .refl)

end Omega.DependentPairs
