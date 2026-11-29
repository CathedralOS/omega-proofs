import PrimitiveEmpty

namespace Omega.PrimitiveEmpty
open Omega.Dependent

-- The object language gives Empty and EmptyElim their own constructors.
inductive Source : Nat → Type where
  | var (i : Fin n) : Source n
  | univ (k : Kind) (l : Level) : Source n
  | pi (A : Source n) (B : Source (n+1)) : Source n
  | lam (A : Source n) (t : Source (n+1)) : Source n
  | app (f a : Source n) : Source n
  | empty : Source n
  | elim (target scrutinee : Source n) : Source n

inductive Name (n : Nat) where
  | localVar (i : Fin n)
  | empty
  | eliminator

def Name.under : Name n → Name (n+1)
  | .localVar i => .localVar i.succ
  | .empty => .empty
  | .eliminator => .eliminator

structure Layout (n m : Nat) where
  vars : Fin n → Fin m
  symbols : Symbols m
  name : Fin m → Name n
  localName : ∀ i, name (vars i) = .localVar i
  emptyName : name symbols.empty = .empty
  elimName : name symbols.eliminator = .eliminator

def Layout.under (l : Layout n m) : Layout (n+1) (m+1) where
  vars := upR l.vars
  symbols := l.symbols.under
  name := Fin.cases (motive := fun _ => Name (n+1)) (.localVar 0) (fun i => (l.name i).under)
  localName := fun i => Fin.cases rfl (fun j => congrArg Name.under (l.localName j)) i
  emptyName := congrArg Name.under l.emptyName
  elimName := congrArg Name.under l.elimName

def layout : Layout 0 2 where
  vars := Fin.elim0
  symbols := closedSymbols
  name := Fin.cases .eliminator (fun _ => .empty)
  localName := fun i => i.elim0
  emptyName := rfl
  elimName := rfl

def lower (l : Layout n m) : Source n → Tm m
  | .var i => .var (l.vars i)
  | .univ k v => .univ k v
  | .pi A B => .pi (lower l A) (lower l.under B)
  | .lam A t => .lam (lower l A) (lower l.under t)
  | .app f a => .app (lower l f) (lower l a)
  | .empty => empty l.symbols
  | .elim ty e => eliminate l.symbols (lower l ty) (lower l e)

inductive Piece (n : Nat) where
  | term (t : Source n)
  | operation
  | operand (ty : Source n)

def read (layout : Layout n m) : Tm m → Option (Piece n)
  | .var i =>
    match layout.name i with
    | .localVar j => some (.term (.var j))
    | .empty => some (.term .empty)
    | .eliminator => some .operation
  | .univ k l => some (.term (.univ k l))
  | .app f a => do
    let head ← read layout f
    let .term x ← read layout a | none
    match head with
    | .term g => return .term (.app g x)
    | .operation => return .operand x
    | .operand target => return .term (.elim target x)
  | .pi A B => do
    let .term a ← read layout A | none
    let .term b ← read layout.under B | none
    return .term (.pi a b)
  | .lam A t => do
    let .term a ← read layout A | none
    let .term b ← read layout.under t | none
    return .term (.lam a b)

theorem read_lower (t : Source n) (l : Layout n m) : read l (lower l t) = some (.term t) := by
  induction t generalizing m with
  | var i => simp [read,lower,l.localName]
  | univ => rfl
  | pi _ _ a b | lam _ _ a b => simp [read,lower,a l,b l.under]
  | app _ _ a b => simp [read,lower,a l,b l]
  | empty => simp [read,lower,empty,l.emptyName]
  | elim _ _ a b => simp [lower,eliminate,read,l.elimName,a l,b l]

theorem lower_injective (l : Layout n m) {a b : Source n} (h : lower l a = lower l b) : a = b := by
  have same := congrArg (read l) h
  simpa only [read_lower,Option.some.injEq,Piece.term.injEq] using same

theorem no_closed_empty (t : Source 0) :
    ¬ Rules u layout.symbols closedContext (.typing (lower layout t) (lower layout .empty)) :=
  no_witness _

#print axioms read_lower
#print axioms lower_injective
#print axioms no_closed_empty
end Omega.PrimitiveEmpty
