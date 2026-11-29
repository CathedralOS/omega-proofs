import Init

namespace Omega.Iota

universe u v

-- An index includes both the member of a mutual block and its actual indices.
-- Shape stores ordinary constructor data. A recursive field may accept a
-- tuple of arguments before it returns a child at the specified index.
structure Description (I : Type u) where
  constructors : Nat
  Shape : Fin constructors → Type u
  output : (k : Fin constructors) → Shape k → I
  recCount : (k : Fin constructors) → Shape k → Nat
  Input : (k : Fin constructors) → (s : Shape k) → Fin (recCount k s) → Type u
  childIndex : (k : Fin constructors) → (s : Shape k) →
    (j : Fin (recCount k s)) → Input k s j → I

inductive Tree {I : Type u} (d : Description I) : I → Type u where
  | node (k : Fin d.constructors) (s : d.Shape k)
      (children : (j : Fin (d.recCount k s)) → (x : d.Input k s j) →
        Tree d (d.childIndex k s j x)) : Tree d (d.output k s)

-- Once the constructor fields are supplied, the types of its hypotheses
-- depend on those fields. Their source order is still observable by the minor.
def Curried : (n : Nat) → (Fin n → Type u) → Type v → Type (max u v)
  | 0, _, R => ULift.{u} R
  | n+1, A, R => A 0 → Curried n (fun i => A i.succ) R

def supply : (n : Nat) → (A : Fin n → Type u) → (R : Type v) →
    Curried n A R → ((i : Fin n) → A i) → R
  | 0, _, _, f, _ => f.down
  | n+1, A, R, f, a => supply n (fun i => A i.succ) R (f (a 0)) (fun i => a i.succ)

def curryAll : (n : Nat) → (A : Fin n → Type u) → (R : Type v) →
    (((i : Fin n) → A i) → R) → Curried n A R
  | 0, _, _, f => ⟨f (fun i => Fin.elim0 i)⟩
  | n+1, A, R, f => fun a => curryAll n (fun i => A i.succ) R (fun args => f (Fin.cases a args))

theorem supply_curry (n : Nat) (A : Fin n → Type u) (R : Type v)
    (f : ((i : Fin n) → A i) → R) (args : (i : Fin n) → A i) :
    supply n A R (curryAll n A R f) args = f args := by
  induction n with
  | zero => exact congrArg f (funext fun i => Fin.elim0 i)
  | succ n ih =>
    simp only [supply,curryAll]
    rw [ih]
    apply congrArg f
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

variable {I : Type u} {d : Description I}
abbrev Motive (d : Description I) := (i : I) → Tree d i → Type v
abbrev Children (d : Description I) (k : Fin d.constructors) (s : d.Shape k) :=
  (j : Fin (d.recCount k s)) → (x : d.Input k s j) → Tree d (d.childIndex k s j x)
abbrev IH (P : Motive d) (k : Fin d.constructors) (s : d.Shape k) (c : Children d k s)
    (j : Fin (d.recCount k s)) := (x : d.Input k s j) → P (d.childIndex k s j x) (c j x)
abbrev Minors (P : Motive d) := (k : Fin d.constructors) → (s : d.Shape k) →
  (c : Children d k s) → Curried (d.recCount k s) (IH P k s c) (P (d.output k s) (.node k s c))

noncomputable def eliminate (P : Motive d) (minor : Minors P) {i : I} (t : Tree d i) : P i t :=
  Tree.rec (motive := fun i t => P i t)
    (fun k s c rec => supply _ _ _ (minor k s c) rec) t

theorem iota (P : Motive d) (minor : Minors P) (k : Fin d.constructors)
    (s : d.Shape k) (c : Children d k s) :
    eliminate P minor (.node k s c) =
      supply (d.recCount k s) (IH P k s c) _ (minor k s c)
        (fun j x => eliminate P minor (c j x)) := rfl

#print axioms supply_curry
#print axioms iota
end Omega.Iota
