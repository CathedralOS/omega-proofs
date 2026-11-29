import Dependent

namespace Omega.Dependent

def liftGround (t : Tm 0) : Tm n := ren Fin.elim0 t

theorem ground_weakening (typing : HasType u .empty t A) (target : Ctx n) :
    HasType u target (liftGround t) (liftGround A) := by
  exact rename_typed typing _ target (fun i => Fin.elim0 i)

theorem ground_independent_of_renaming (t : Tm 0) (r : Ren n m) :
    ren r (liftGround t) = liftGround t := by
  unfold liftGround
  rw [ren_ren]
  congr 1
  funext i
  exact Fin.elim0 i

#print axioms ground_weakening
#print axioms ground_independent_of_renaming

end Omega.Dependent
