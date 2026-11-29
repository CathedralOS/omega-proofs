import EmptySyntax
namespace Omega.PrimitiveEmpty
open Omega.Dependent

def Source.rename (r : Ren n m) : Source n → Source m
  | .var i => .var (r i)
  | .univ k l => .univ k l
  | .pi A B => .pi (A.rename r) (B.rename (upR r))
  | .lam A t => .lam (A.rename r) (t.rename (upR r))
  | .app f x => .app (f.rename r) (x.rename r)
  | .empty => .empty
  | .elim ty e => .elim (ty.rename r) (e.rename r)

structure RenameMap (l : Layout n p) (d : Layout m q) (r : Ren n m) (s : Ren p q) : Prop where
  vars : ∀ i, d.vars (r i) = s (l.vars i)
  typeName : d.symbols.empty = s l.symbols.empty
  opName : d.symbols.eliminator = s l.symbols.eliminator

theorem RenameMap.under (g : RenameMap l d r s) : RenameMap l.under d.under (upR r) (upR s) := by
  constructor
  · intro i; exact Fin.cases rfl (fun j => congrArg Fin.succ (g.vars j)) i
  · exact congrArg Fin.succ g.typeName
  · exact congrArg Fin.succ g.opName

theorem lower_rename (t : Source n) (l : Layout n p) (d : Layout m q) (g : RenameMap l d r s) :
    lower d (t.rename r) = ren s (lower l t) := by
  induction t generalizing m p q with
  | var i => exact congrArg Tm.var (g.vars i)
  | univ => rfl
  | pi _ _ a b | lam _ _ a b => simp only [Source.rename,lower,ren,a _ _ g,b _ _ g.under]
  | app _ _ a b => simp only [Source.rename,lower,ren,a _ _ g,b _ _ g]
  | empty => exact congrArg Tm.var g.typeName
  | elim _ _ a b => simp only [Source.rename,lower,ren,eliminate,a _ _ g,b _ _ g,g.opName]

def Source.lift (σ : Fin n → Source m) : Fin (n+1) → Source (m+1) :=
  Fin.cases (.var 0) (fun i => (σ i).rename Fin.succ)

def Source.subst (σ : Fin n → Source m) : Source n → Source m
  | .var i => σ i
  | .univ k l => .univ k l
  | .pi A B => .pi (A.subst σ) (B.subst (lift σ))
  | .lam A t => .lam (A.subst σ) (t.subst (lift σ))
  | .app f x => .app (f.subst σ) (x.subst σ)
  | .empty => .empty
  | .elim ty e => .elim (ty.subst σ) (e.subst σ)

structure SubMap (l : Layout n p) (d : Layout m q) (σ : Fin n → Source m) (τ : Sub p q) : Prop where
  vars : ∀ i, lower d (σ i) = τ (l.vars i)
  typeName : Tm.var d.symbols.empty = τ l.symbols.empty
  opName : Tm.var d.symbols.eliminator = τ l.symbols.eliminator

private theorem wk_map (d : Layout n m) : RenameMap d d.under Fin.succ Fin.succ :=
  ⟨fun _ => rfl,rfl,rfl⟩

theorem SubMap.under (g : SubMap l d σ τ) : SubMap l.under d.under (Source.lift σ) (upS τ) := by
  constructor
  · intro i
    refine Fin.cases rfl (fun j => ?_) i
    exact (lower_rename (σ j) d d.under (wk_map d)).trans (congrArg wk (g.vars j))
  · exact congrArg wk g.typeName
  · exact congrArg wk g.opName

theorem lower_substitute (t : Source n) (l : Layout n p) (d : Layout m q) (g : SubMap l d σ τ) :
    lower d (t.subst σ) = sub τ (lower l t) := by
  induction t generalizing m p q with
  | var i => exact g.vars i
  | univ => rfl
  | pi _ _ a b | lam _ _ a b => simp only [Source.subst,lower,sub,a _ _ g,b _ _ g.under]
  | app _ _ a b => simp only [Source.subst,lower,sub,a _ _ g,b _ _ g]
  | empty => exact g.typeName
  | elim _ _ a b => simp only [Source.subst,lower,sub,eliminate,a _ _ g,b _ _ g,g.opName]

def Source.plug (a : Source n) (b : Source (n+1)) := b.subst (Fin.cases a Source.var)

theorem lower_plug (a : Source n) (b : Source (n+1)) (l : Layout n m) :
    lower l (a.plug b) = plug (lower l a) (lower l.under b) := by
  apply lower_substitute
  exact ⟨fun i => Fin.cases rfl (fun _ => rfl) i,rfl,rfl⟩

theorem source_beta (A a : Source n) (b : Source (n+1)) (l : Layout n m) :
    Omega.FormationTyping.Declarative.Equal (lower l (.app (.lam A b) a)) (lower l (a.plug b)) := by
  rw [lower_plug]
  exact .beta .contract

#print axioms lower_rename
#print axioms lower_substitute
#print axioms lower_plug
#print axioms source_beta
end Omega.PrimitiveEmpty
