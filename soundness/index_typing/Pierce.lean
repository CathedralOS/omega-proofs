import Spine
import Preservation

namespace Omega.IndexTyping
open Omega.Dependent

theorem Cast.root_eq (cast : Cast u Γ X Y) : Preservation.RootEq X Y := by
  induction cast with
  | refl => exact .refl
  | down => exact .beta
  | up => exact .symm .beta
  | trans _ _ first second => exact .trans first second

-- In this fragment all four constructors of Cast preserve the unique terminal
-- outer Pi. The same statement would need a different proof if conversion
-- included congruence underneath a Pi.
theorem cast_pi_injective (cast : Cast u Γ (.pi A B) (.pi C D)) : A = C ∧ B = D :=
  Preservation.pi_injective cast.root_eq

#print axioms Cast.root_eq
#print axioms cast_pi_injective
end Omega.IndexTyping
