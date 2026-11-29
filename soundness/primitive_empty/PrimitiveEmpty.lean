import Consistency

namespace Omega.PrimitiveEmpty
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Declarative DependentRules Contextual Omega.Consistency

-- Two reserved neutral variables give the primitives a representation in the
-- existing calculus. Descending under a binder weakens both names.
structure Symbols (n : Nat) where
  empty : Fin n
  eliminator : Fin n

def Symbols.under (s : Symbols n) : Symbols (n+1) := ⟨s.empty.succ,s.eliminator.succ⟩
def empty (s : Symbols n) : Tm n := .var s.empty
def eliminate (s : Symbols n) (target scrutinee : Tm n) : Tm n :=
  .app (.app (.var s.eliminator) target) scrutinee

inductive Rules (u : Nat) : {n : Nat} → Symbols n → Ctx n → Claim n → Prop where
  | var (i : Fin n) : Rules u s Γ (.typing (.var i) (Γ.get i))
  | sort : l.Scoped u → Rules u s Γ (.typing (.univ k l) (.univ .relevant (.next l)))
  | pi : Rules u s Γ (.typing A (.univ ka i)) → Rules u s.under (.ext Γ A) (.typing B (.univ kb j)) →
      Rules u s Γ (.typing (.pi A B) (.univ kb (.join i j)))
  | lam : Rules u s Γ (.typing A (.univ ka i)) → Rules u s.under (.ext Γ A) (.typing B (.univ kb j)) →
      Rules u s.under (.ext Γ A) (.typing t B) → Rules u s Γ (.typing (.lam A t) (.pi A B))
  | app : Rules u s Γ (.typing f (.pi A B)) → Rules u s Γ (.typing a A) →
      Rules u s Γ (.typing (.app f a) (plug a B))
  | coreConvert : Rules u s Γ (.typing t S) → Equal S T → Rules u s Γ (.typing T (.univ k l)) →
      Rules u s Γ (.typing t T)
  | convert : Rules u s Γ (.typing t S) → Rules u s Γ (.conversion S T (.univ k l)) →
      Rules u s Γ (.typing T (.univ k l)) → Rules u s Γ (.typing t T)
  | coreEq : Rules u s Γ (.typing a T) → Rules u s Γ (.typing b T) → Equal a b →
      Rules u s Γ (.conversion a b T)
  | strict : Rules u s Γ (.typing P (.univ .strict l)) → Rules u s Γ (.typing a P) →
      Rules u s Γ (.typing b P) → Rules u s Γ (.conversion a b P)
  | eta : Rules u s Γ (.typing f (.pi A B)) → Rules u s Γ (.typing (.pi A B) (.univ k l)) →
      Rules u s Γ (.typing (.lam A (FunctionEta.freshApp f)) (.pi A B)) →
      Rules u s Γ (.conversion f (.lam A (FunctionEta.freshApp f)) (.pi A B))
  | lambdaEq : Rules u s Γ (.typing A (.univ ka i)) → Rules u s.under (.ext Γ A) (.typing B (.univ kb j)) →
      Rules u s.under (.ext Γ A) (.conversion b c B) → Rules u s Γ (.conversion (.lam A b) (.lam A c) (.pi A B))
  | appEq : Rules u s Γ (.conversion f g (.pi A B)) → Rules u s Γ (.conversion a b A) →
      Rules u s Γ (.typing (.app f a) (plug a B)) → Rules u s Γ (.typing (.app g b) (plug a B)) →
      Rules u s Γ (.conversion (.app f a) (.app g b) (plug a B))
  | symm : Rules u s Γ (.conversion a b T) → Rules u s Γ (.conversion b a T)
  | trans : Rules u s Γ (.conversion a b T) → Rules u s Γ (.conversion b c T) → Rules u s Γ (.conversion a c T)
  | atType : Rules u s Γ (.conversion a b S) → Equal S T → Rules u s Γ (.typing T (.univ k l)) →
      Rules u s Γ (.conversion a b T)
  | transportEq : Rules u s Γ (.conversion a b S) → Rules u s Γ (.conversion S T (.univ k l)) →
      Rules u s Γ (.typing T (.univ k l)) → Rules u s Γ (.conversion a b T)
  | primitive : Rules u s Γ (.typing (empty s) (.univ .strict (.lit 0)))
  | elim : Rules u s Γ (.typing target (.univ k l)) → Rules u s Γ (.typing scrutinee (empty s)) →
      Rules u s Γ (.typing (eliminate s target scrutinee) target)
  | elimEq : Rules u s Γ (.conversion leftType rightType (.univ k l)) →
      Rules u s Γ (.conversion leftScrutinee rightScrutinee (empty s)) →
      Rules u s Γ (.conversion (eliminate s leftType leftScrutinee)
        (eliminate s rightType rightScrutinee) leftType)

theorem of_ordinary {Γ : Ctx n} (p : Derivation u Γ q) (s : Symbols n) : Rules u s Γ q := by
  induction p with
  | var i => exact .var i
  | sort h => exact .sort h
  | pi _ _ a b => exact .pi (a s) (b s.under)
  | lam _ _ _ a b t => exact .lam (a s) (b s.under) (t s.under)
  | app _ _ f a => exact .app (f s) (a s)
  | coreConvert _ eq _ a t => exact .coreConvert (a s) eq (t s)
  | convert _ _ _ a eq t => exact .convert (a s) (eq s) (t s)
  | coreEq _ _ eq a b => exact .coreEq (a s) (b s) eq
  | strict _ _ _ p a b => exact .strict (p s) (a s) (b s)
  | eta _ _ _ f t e => exact .eta (f s) (t s) (e s)
  | lambdaEq _ _ _ a b t => exact .lambdaEq (a s) (b s.under) (t s.under)
  | appEq _ _ _ _ f a l r => exact .appEq (f s) (a s) (l s) (r s)
  | symm _ a => exact .symm (a s)
  | trans _ _ a b => exact .trans (a s) (b s)
  | atType _ eq _ a t => exact .atType (a s) eq (t s)
  | transportEq _ _ _ a eq t => exact .transportEq (a s) (eq s) (t s)

structure Env (ρ : Nat → Nat) (s : Symbols n) (Γ : Ctx n) (σ τ : VEnv n) : Prop where
  terms : Envs ρ Γ σ τ
  lhs : σ s.empty = EmptyCode
  rhs : τ s.empty = EmptyCode

theorem Env.symm (e : Env ρ s Γ σ τ) : Env ρ s Γ τ σ := ⟨e.terms.symm,e.rhs,e.lhs⟩
theorem Env.left (e : Env ρ s Γ σ τ) : Env ρ s Γ σ σ := ⟨e.terms.left,e.lhs,e.lhs⟩
theorem Env.right (e : Env ρ s Γ σ τ) : Env ρ s Γ τ τ := ⟨e.terms.right,e.rhs,e.rhs⟩
theorem Env.ext (e : Env ρ s Γ σ τ) (p : At ρ (sub σ A) (sub τ A) x y) :
    Env ρ s.under (.ext Γ A) (push σ x) (push τ y) := ⟨.ext e.terms p,e.lhs,e.rhs⟩

theorem fundamental {s : Symbols n} {Γ : Ctx n} (p : Rules u s Γ q) (ρ : Nat → Nat)
    {σ τ : VEnv n} (e : Env ρ s Γ σ τ) : Holds ρ σ τ q := by
  induction p with
  | var i => exact e.terms.get i
  | sort l => exact at_universe.mpr ⟨_,sort_code (.beta .refl) (.beta .refl) (Nat.lt_succ_self _)⟩
  | pi _ _ a b => exact product (a e) (fun xy => b (e.ext xy))
  | lam _ _ _ a b t => exact lambdaPair (a e) (fun xy => b (e.ext xy)) (fun xy => t (e.ext xy))
  | app _ _ f a => simpa only [Holds,sub,sub_plug] using apply_at (f e) (a e)
  | coreConvert _ h _ a _ => exact (a e).ordinary (h.subst σ) (h.subst τ)
  | convert _ _ _ a eq t => exact (a e).convert (eq e) (t e)
  | coreEq _ _ h a _ => exact (a e).rewrite (.beta .refl) (h.subst τ)
  | strict _ _ _ p a b => exact strictPair (p e) (a e.left) (b e.right)
  | eta _ _ _ f _ _ => exact etaPair (f e)
  | lambdaEq _ _ _ a b t => exact lambdaPair (a e) (fun xy => b (e.ext xy)) (fun xy => t (e.ext xy))
  | appEq _ _ _ _ f a t _ =>
    apply At.withTypes (types := t e)
    simpa only [Holds,sub,sub_plug] using apply_at (f e) (a e)
  | symm _ a => exact (a e.symm).symm
  | trans _ _ a b => exact (a e).chain (b e.right)
  | atType _ h _ a _ => exact (a e).ordinary (h.subst σ) (h.subst τ)
  | transportEq _ _ _ a eq t => exact (a e).convert (eq e) (t e)
  | primitive =>
    simpa only [Holds,sub,empty,e.lhs,e.rhs] using empty_element ρ (.lit 0)
  | elim _ _ _ arg | elimEq _ _ _ arg =>
    have bad := arg e
    simp only [Holds,empty,sub,e.lhs,e.rhs] at bad
    exact False.elim (empty_elimination bad)

def closedSymbols : Symbols 2 := ⟨1,0⟩
def closedContext : Ctx 2 := .ext (.ext .empty (.univ .strict (.lit 0))) (.univ .strict (.lit 0))
private def base : VEnv 2 := push (push (Fin.elim0 : VEnv 0) EmptyCode) EmptyCode

theorem initial (ρ : Nat → Nat) : Env ρ closedSymbols closedContext base base := by
  have p := empty_element ρ (.lit 0)
  exact ⟨.ext (.ext .empty p) p,rfl,rfl⟩

theorem no_witness (t : Tm 2) : ¬ Rules u closedSymbols closedContext (.typing t (empty closedSymbols)) := by
  intro typed
  have witness := fundamental typed (fun _ => 0) (initial _)
  exact empty_elimination witness

-- Open elimination is derivable even though the added local assumption
-- prevents the whole context from being interpreted by a closed environment.
theorem open_elimination (k : Kind) (l : Level) (h : l.Scoped u) :
    Rules u closedSymbols.under (.ext closedContext (empty closedSymbols))
      (.typing (eliminate closedSymbols.under (.univ k l) (.var 0)) (.univ k l)) :=
  .elim (.sort h) (.var 0)

theorem nested_elimination (k : Kind) (l : Level) (h : l.Scoped u) :
    Rules u closedSymbols.under (.ext closedContext (empty closedSymbols))
      (.typing (eliminate closedSymbols.under (.univ k l)
        (eliminate closedSymbols.under (empty closedSymbols.under) (.var 0))) (.univ k l)) :=
  .elim (.sort h) (.elim .primitive (.var 0))

#print axioms fundamental
#print axioms of_ordinary
#print axioms initial
#print axioms no_witness
#print axioms open_elimination
#print axioms nested_elimination
end Omega.PrimitiveEmpty
