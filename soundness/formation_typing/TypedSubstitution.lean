import ContextSubstitution
import FunctionEtaCertificate

namespace Omega.FormationTyping
open Omega.Dependent Declarative

namespace FunctionEtaCertificate

theorem Checked.regularity (ctx : Formed u Γ) (proof : Checked u Γ t T) : Sorted u Γ T :=
  Contextual.has_sorted ctx proof

theorem Checked.substitute {Γ : Ctx m} (proof : Checked u Γ t T) (σ : Sub m n) (Δ : Ctx n)
    (env : TypedEnvironment u Γ Δ σ) : Checked u Δ (sub σ t) (sub σ T) :=
  Contextual.Judgment.substitute proof σ Δ env

end FunctionEtaCertificate

#print axioms FunctionEtaCertificate.Checked.regularity
#print axioms FunctionEtaCertificate.Checked.substitute
end Omega.FormationTyping
