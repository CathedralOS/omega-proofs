-- A frame is the operation waiting for its operand to finish head reduction.
-- Each α is an arbitrary term handle. No assumption identifies distinct fields.
namespace Omega.Reduction

inductive Frame (α : Type) where
  | apply (fn arg : α) | fst (pair : α) | snd (pair : α)
  | caseTwo (motive zeroBranch oneBranch scrutinee : α)
  | idElim (motive base endpoint equality : α)
  | squashElim (prop fn scrutinee : α) | boxElim (motive body scrutinee : α)
  | other

inductive Head (α : Type) where
  | lambda (domain body : α) | pair (first second : α)
  | twoZero | twoOne | refl (ty value : α)
  | squashIntro (ty value : α) | boxIntro (ty value : α)
  | other

-- Substitution and application construction are named requests to the rest
-- of the kernel. This statement checks their operands and their order.
inductive Action (α : Type) where
  | select (value : α)
  | substitute (body argument : α)
  | apply (fn arg : α)

def specifiedStep : Frame α → Head α → Option (Action α)
  | .apply _ arg, .lambda _ body => some (.substitute body arg)
  | .fst _, .pair first _ => some (.select first)
  | .snd _, .pair _ second => some (.select second)
  | .caseTwo _ left _ _, .twoZero => some (.select left)
  | .caseTwo _ _ right _, .twoOne => some (.select right)
  | .idElim _ base _ _, .refl _ _ => some (.select base)
  | .squashElim _ fn _, .squashIntro _ value => some (.apply fn value)
  | .boxElim _ fn _, .boxIntro _ value => some (.apply fn value)
  | _, _ => none

end Omega.Reduction
