import Application

namespace Omega.TypedBeta
open Omega.Dependent
open Omega.ApplicationTyped (TypePath transport)
open Omega.TermSubstitution (Tree encode replace two encoded_plug)
open Omega.Remap (erase)

-- Stack entries are outermost first. Popping the last entry applies its
-- argument to the focus before any argument stored farther out.
def fill : List (Tm n) → Tm n → Tm n
  | [], t => t
  | a::rest, t => .app (fill rest t) a

inductive Frames (u : Nat) (Γ : Ctx n) (focusType : Tm n) : List (Tm n) → Tm n → Prop where
  | empty : Frames u Γ focusType [] focusType
  | outer : Frames u Γ focusType pending F → TypePath u Γ F (.pi A B) →
      HasType u Γ a A → Frames u Γ focusType (a::pending) (plug a B)

inductive TypedReduction (u : Nat) (Γ : Ctx n) : Tm n → Tm n → Tm n → Prop where
  | beta : HasType u Γ A (.univ k i) → HasType u (.ext Γ A) B (.univ l j) →
      HasType u (.ext Γ A) t B → HasType u Γ a A →
      TypedReduction u Γ (.app (.lam A t) a) (plug a t) (plug a B)
  | left : TypedReduction u Γ t v F → TypePath u Γ F (.pi A B) → HasType u Γ a A →
      TypedReduction u Γ (.app t a) (.app v a) (plug a B)

theorem preservation (wf : WellFormed u Γ) (r : TypedReduction u Γ x y T) :
    HasType u Γ x T ∧ HasType u Γ y T := by
  induction r with
  | beta dom cod body arg => exact beta_preservation wf dom cod body arg
  | left _ head arg ih => exact ⟨.app (transport head ih.1) arg,.app (transport head ih.2) arg⟩

theorem under_frames (r : TypedReduction u Γ x y T) (stack : Frames u Γ T args result) :
    TypedReduction u Γ (fill args x) (fill args y) result := by
  induction stack with
  | empty => exact r
  | outer _ path arg ih => exact .left ih path arg

abbrev enc (p : Kind → Level → Nat) (t : Tm n) := encode p (erase t)
def fillTree : List Tree → Tree → Tree
  | [], x => x
  | a::rest, x => two 3 0 0 (fillTree rest x) a

-- This is the drop-last equation defining the Verus frame interpretation.
theorem fillTree_push (fs : List Tree) (a x : Tree) :
    fillTree (fs ++ [a]) x = fillTree fs (two 3 0 0 x a) := by
  induction fs with
  | nil => rfl
  | cons h tail ih => exact congrArg (fun z => two 3 0 0 z h) ih

theorem distinct_frame_order (f a b : Tree) :
    fillTree [b,a] f = two 3 0 0 (two 3 0 0 f a) b := rfl

theorem encode_fill (p) (frames : List (Tm n)) (t : Tm n) :
    enc p (fill frames t) = fillTree (frames.map (enc p)) (enc p t) := by
  induction frames with
  | nil => rfl
  | cons a rest ih => exact congrArg (fun z => two 3 0 0 z (enc p a)) ih

-- These two represented states are exactly the before/after equations at
-- the Rust beta back edge. The proof derives the surviving judgment.
theorem contextual_beta (p) (wf : WellFormed u Γ) (dom : HasType u Γ A (.univ k i))
    (cod : HasType u (.ext Γ A) B (.univ l j)) (body : HasType u (.ext Γ A) t B)
    (arg : HasType u Γ a A) (stack : Frames u Γ (plug a B) args T)
    (source : before = fillTree (args.map (enc p)) (enc p (.app (.lam A t) a)))
    (target : after = fillTree (args.map (enc p)) (replace (enc p t) 0 (enc p a))) :
    ∃ x y, enc p x = before ∧ enc p y = after ∧
      TypedReduction u Γ x y T ∧ HasType u Γ x T ∧ HasType u Γ y T := by
  have r := under_frames (.beta dom cod body arg) stack
  refine ⟨_,_,(encode_fill ..).trans source.symm,?_,r,(preservation wf r)⟩
  rw [encode_fill, target]
  exact congrArg (fillTree _) (encoded_plug p a t)

#print axioms preservation
#print axioms under_frames
#print axioms encode_fill
#print axioms fillTree_push
#print axioms distinct_frame_order
#print axioms contextual_beta

-- The codomain is genuinely dependent: in Γ,X:Type₁ it is (x:X) → X.
-- Its application to Type₀ computes the Pi head used for an identity.
theorem computed_function_head :
    let zero := Level.lit 0
    let U := Tm.univ (n := 0) .relevant zero
    let V := Tm.univ (n := 0) .relevant (.next zero)
    TypePath 0 .empty (.app (.lam V identityFamily) U) (.pi U (wk U)) := by
  dsimp only
  let V : Tm 0 := .univ .relevant (.next (.lit 0))
  let Γ := Ctx.ext .empty V
  have dom : HasType 0 Γ (.var 0) (.univ .relevant (.next (.lit 0))) := .var 0
  have cod : HasType 0 (.ext Γ (.var 0)) (.var 1) (.univ .relevant (.next (.lit 0))) := .var 1
  exact .down (.sort (l := .next (.lit 0)) trivial) (.pi dom cod) (.sort (l := .lit 0) trivial) .same

#print axioms computed_function_head
end Omega.TypedBeta
