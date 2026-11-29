import FieldTyping
import TemplateAgreement
import Sites

namespace Omega.IotaFormation.Specialization
open Omega.Dependent
open Omega.Telescope (Args)
open Omega.IotaFormation.Minor Omega.IotaFormation.Transport Omega.IotaFormation.TemplateAgreement

def move (cut amount : Nat) (t : Raw) := shift t cut amount

theorem field_agreement (dummy : ∀ {k}, Tm k) (params : Args m p) (extra : Args m (nm+c))
    (fields : Args m j) (g : Globals ((m+p)+j)) (read : decode g raw = some t)
    (fits : j < 2^32 ∧ nm+c < 2^32) :
    ∃ moved, decode (moveGlobals (underN (bump (m+p) (nm+c)) j) g)
        (Sites.field_domain move j nm c raw) = some moved ∧
      (((pack params).append extra).append fields).instantiateUnder dummy 0 moved =
        ((pack params).append fields).instantiateUnder dummy 0 t := by
  rw [Sites.field_domain_map _ _ _ _ _ fits]
  exact ⟨_,decode_shift _ _ _ _ _ (index_insert (m+p) (nm+c) j) read,ordinary_under ..⟩

-- At depth r the index template protects all local arguments. At depth m a
-- binder domain protects only its predecessors. The two Rust call sites have
-- the same mathematical action for any given depth.
theorem child_template_agreement (dummy : ∀ {k}, Tm k) (params : Args m p) (extra : Args m (nm+c))
    (fields : Args m j) (later : Args m (nf-j+q)) (depth : Nat)
    (g : Globals (((m+p)+j)+depth)) {t : Tm (((m+p)+j)+depth)}
    (read : decode g raw = some t) (inside : j ≤ nf)
    (fits : depth+j < 2^32 ∧ nm+c < 2^32 ∧ nf-j+q < 2^32) :
    let first := underN (underN (bump (m+p) (nm+c)) j) depth
    let second := underN (bump (((m+p)+(nm+c))+j) (nf-j+q)) depth
    let interpret := moveGlobals second (moveGlobals first g)
    ∃ moved, decode interpret (Sites.ih_index move depth j nm c nf q raw) = some moved ∧
      decode interpret (Sites.ih_domain move depth j nm c nf q raw) = some moved ∧
      ((((pack params).append extra).append fields).append later).instantiateUnder dummy depth moved =
        ((pack params).append fields).instantiateUnder dummy depth t := by
  dsimp only
  rw [Sites.ih_index_map _ _ _ _ _ _ _ _ inside fits,Sites.ih_domain_map _ _ _ _ _ _ _ _ inside fits]
  have first := decode_shift _ _ _ _ _ (index_first (m+p) (nm+c) j depth) read
  have second := decode_shift _ _ _ _ _ (index_insert (((m+p)+(nm+c))+j) (nf-j+q) depth) first
  rw [ren_ren] at second
  exact ⟨_,second,second,recursive_under ..⟩

#print axioms field_agreement
#print axioms child_template_agreement
end Omega.IotaFormation.Specialization
