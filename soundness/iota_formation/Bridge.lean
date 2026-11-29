import Sites
import Transport
import Plug

namespace Omega.IotaFormation.Bridge
open Omega.Dependent
open Transport
open Omega.Remap (Raw erase shift erase_shift)
open Omega.TermSubstitution (Tree encode lift encode_shift)

abbrev Program := {V : Type} → Sites.Move V → V → V
def treeShift (cut amount : Nat) (t : Tree) := lift t cut amount

-- The same extracted sequence operates on both a term and its type. The
-- encoded equality relates it to the tree operation used in the shift proof.
def Preserves (site : Program) (ρ : Ren m n) (Δ : Ctx n) (u : Nat) (t A : Tm m) : Prop :=
  HasType u Δ (ren ρ t) (ren ρ A) ∧
  erase (ren ρ t) = site shift (erase t) ∧ erase (ren ρ A) = site shift (erase A) ∧
  ∀ p, encode p (erase (ren ρ t)) = site treeShift (encode p (erase t)) ∧
       encode p (erase (ren ρ A)) = site treeShift (encode p (erase A))

theorem one (site : Program) (stages : ∀ {V : Type} (op : Sites.Move V) x, site op x = op c a x)
    (Γ : Ctx n) (ins : Tel n a) (keep : Tel n c) (typed : HasType u (keep.context Γ) t A) :
    Preserves site (underN (bump n a) c) ((keep.map (bump n a)).context (ins.context Γ)) u t A := by
  let ρ := underN (bump n a) c
  have raw (x : Tm (n+c)) : erase (ren ρ x) = shift c a (erase x) :=
    erase_shift x ρ c a (index_insert n a c)
  have encoded (p) (x : Tm (n+c)) :
      encode p (erase (ren ρ x)) = site treeShift (encode p (erase x)) := by
    rw [raw, encode_shift, stages]
    rfl
  exact ⟨single_typed Γ ins keep typed, (raw t).trans (stages shift _).symm,
    (raw A).trans (stages shift _).symm, fun p => ⟨encoded p t, encoded p A⟩⟩

theorem two (site : Program) (stages : ∀ {V : Type} (op : Sites.Move V) x,
      site op x = op r b (op (r+j) a x))
    (Γ : Ctx n) (ins : Tel n a) (fields : Tel n j) (args : Tel (n+j) r)
    (after : Tel ((n+a)+j) b) (typed : HasType u (args.context (fields.context Γ)) t A) :
    Preserves site (twoRen n a j r b) (target Γ ins fields args after) u t A := by
  let first := underN (underN (bump n a) j) r
  let second := underN (bump ((n+a)+j) b) r
  have raw (x : Tm ((n+j)+r)) : erase (ren (twoRen n a j r b) x) =
      shift r b (shift (r+j) a (erase x)) := by
    change erase (ren (second ∘ first) x) = _
    rw [← ren_ren, erase_shift _ second r b (index_insert ((n+a)+j) b r),
      erase_shift _ first (r+j) a (index_first n a j r)]
  have encoded (p) (x : Tm ((n+j)+r)) : encode p (erase (ren (twoRen n a j r b) x)) =
      site treeShift (encode p (erase x)) := by
    rw [raw, encode_shift, encode_shift, stages]
    rfl
  exact ⟨two_typed Γ ins fields args after typed, (raw t).trans (stages shift _).symm,
    (raw A).trans (stages shift _).symm, fun p => ⟨encoded p t, encoded p A⟩⟩

def OneSite (site : Program) (c a : Nat) : Prop :=
  ∀ {n u} (Γ : Ctx n) (ins : Tel n a) (keep : Tel n c) {t A},
    HasType u (keep.context Γ) t A →
    Preserves site (underN (bump n a) c) ((keep.map (bump n a)).context (ins.context Γ)) u t A

def TwoSite (site : Program) (j r a b : Nat) : Prop :=
  ∀ {n u} (Γ : Ctx n) (ins : Tel n a) (fields : Tel n j) (args : Tel (n+j) r)
    (after : Tel ((n+a)+j) b) {t A}, HasType u (args.context (fields.context Γ)) t A →
    Preserves site (twoRen n a j r b) (target Γ ins fields args after) u t A

theorem motive_index (b m : Nat) (fits : b < 2^32 ∧ m < 2^32) :
    OneSite (fun op => Sites.motive_index op b m) b m := by
  intro n u Γ ins keep t A ht
  exact one _ (fun op x => Sites.motive_index_map op b m x fits) Γ ins keep ht

theorem minor_output (nf nm c nr : Nat)
    (fits : nf < 2^32 ∧ nm+c < 2^32 ∧ nr < 2^32) :
    TwoSite (fun op => Sites.minor_output op nf nm c nr) nf 0 (nm+c) nr := by
  intro n u Γ ins fields args after t A ht
  apply two _ _ Γ ins fields args after ht
  intro V op x
  simpa only [Nat.zero_add] using Sites.minor_output_map op nf nm c nr x fits

theorem ih_index (r j nm c nf q : Nat) (inside : j ≤ nf)
    (fits : r+j < 2^32 ∧ nm+c < 2^32 ∧ nf-j+q < 2^32) :
    TwoSite (fun op => Sites.ih_index op r j nm c nf q) j r (nm+c) (nf-j+q) := by
  intro n u Γ ins fields args after t A ht
  exact two _ (fun op x => Sites.ih_index_map op r j nm c nf q x inside fits) Γ ins fields args after ht

theorem ih_domain (m j nm c nf q : Nat) (inside : j ≤ nf)
    (fits : m+j < 2^32 ∧ nm+c < 2^32 ∧ nf-j+q < 2^32) :
    TwoSite (fun op => Sites.ih_domain op m j nm c nf q) j m (nm+c) (nf-j+q) := by
  intro n u Γ ins fields args after t A ht
  exact two _ (fun op x => Sites.ih_domain_map op m j nm c nf q x inside fits) Γ ins fields args after ht

theorem field_domain (j nm c : Nat) (fits : j < 2^32 ∧ nm+c < 2^32) :
    OneSite (fun op => Sites.field_domain op j nm c) j (nm+c) := by
  intro n u Γ ins keep t A ht
  exact one _ (fun op x => Sites.field_domain_map op j nm c x fits) Γ ins keep ht

theorem tail_index (b nm nc : Nat) (fits : b < 2^32 ∧ nm+nc < 2^32) :
    OneSite (fun op => Sites.tail_index op b nm nc) b (nm+nc) := by
  intro n u Γ ins keep t A ht
  exact one _ (fun op x => Sites.tail_index_map op b nm nc x fits) Γ ins keep ht

#print axioms motive_index
#print axioms minor_output
#print axioms ih_index
#print axioms ih_domain
#print axioms field_domain
#print axioms tail_index
end Omega.IotaFormation.Bridge
