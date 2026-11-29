import Mathlib.Data.Int.Cast.Prod

namespace OmegaProofs.ProductIntegerCast

universe u v
variable {A : Type u} {B : Type v} [AddGroupWithOne A] [AddGroupWithOne B]

theorem first (n : ℤ) : (n : A × B).1 = (n : A) := Prod.fst_intCast n
theorem second (n : ℤ) : (n : A × B).2 = (n : B) := Prod.snd_intCast n

set_option linter.auxLemma false
theorem fromNat (n : ℕ) : (((n : ℤ) : A), ((n : ℤ) : B)) = (n : A × B) :=
  Prod.instAddGroupWithOne._proof_1 n
theorem fromNeg (n : ℕ) : (((Int.negSucc n : ℤ) : A), ((Int.negSucc n : ℤ) : B)) =
    -((n + 1 : ℕ) : A × B) := Prod.instAddGroupWithOne._proof_2 n
theorem subtract (x y : A × B) : x - y = x + -y := Prod.instAddGroupWithOne._proof_3 x y
theorem zeroScalar (a : A × B) : (0 : ℤ) • a = 0 := Prod.instAddGroupWithOne._proof_4 a
theorem succScalar (n : ℕ) (a : A × B) : (n.succ : ℤ) • a = (n : ℤ) • a + a :=
  Prod.instAddGroupWithOne._proof_5 n a
theorem negScalar (n : ℕ) (a : A × B) : Int.negSucc n • a = -((n.succ : ℤ) • a) :=
  Prod.instAddGroupWithOne._proof_6 n a
theorem cancelNeg (a : A × B) : -a + a = 0 := Prod.instAddGroupWithOne._proof_7 a

-- Product operations applied to arbitrary pairs are the component operations.
example (n : ℤ) : (n : A × B) = ((n : A), (n : B)) := rfl
example (x : A × B) : (x.1, x.2) = x := rfl
example (a c : A) (b d : B) : (a,b) - (c,d) = (a-c,b-d) := rfl
example (a c : A) (b d : B) : (a,b) + (c,d) = (a+c,b+d) := rfl
example (a : A) (b : B) : -(a,b) = (-a,-b) := rfl
example (n : ℤ) (a : A) (b : B) : n • (a,b) = (n • a, n • b) := rfl
example : (0 : A × B) = ((0 : A), (0 : B)) := rfl
example {a x : A} {b y : B} : a = x → b = y → (a,b) = (x,y) := fun h k => Prod.ext h k
-- The ordinary group provides all seven uniformly quantified laws for each component.
example (n : ℕ) (x y : A) :
    (((n : ℤ) : A) = (n : A)) ∧ (((Int.negSucc n : ℤ) : A) = -((n + 1 : ℕ) : A)) ∧
    (x-y = x + -y) ∧ ((0 : ℤ) • x = 0) ∧
    ((n.succ : ℤ) • x = (n : ℤ) • x + x) ∧ (Int.negSucc n • x = -((n.succ : ℤ) • x)) ∧ -x + x = 0 := by
  refine ⟨Int.cast_natCast n, Int.cast_negSucc n, sub_eq_add_neg x y, zero_zsmul x, ?_, ?_, neg_add_cancel x⟩
  · exact SubNegMonoid.zsmul_succ' n x
  · exact SubNegMonoid.zsmul_neg' n x

#print axioms first
#print axioms second
#print axioms fromNat
#print axioms fromNeg
#print axioms subtract
#print axioms zeroScalar
#print axioms succScalar
#print axioms negScalar
#print axioms cancelNeg

end OmegaProofs.ProductIntegerCast
