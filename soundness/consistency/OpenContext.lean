import TypingShape
import Consistency

namespace Omega.Consistency.OpenContext
open Omega.Dependent Omega.FormationLevels Omega.FormationTyping Declarative DependentRules DependentPiInversion
open ProductReflection TypingShape
open ContextualReduction (Path)

-- A reserved neutral can represent a variable without choosing a closed
-- inhabitant for its declared type. Applying that variable keeps it neutral.
abbrev opaqueWorld : World := ⟨true⟩
local instance : World := opaqueWorld

private theorem symbol : NeutralValue EmptyCode := ⟨EmptyCode,.beta .refl,.symbol⟩

theorem related_neutrals (code : Meaning ρ rank k T R r) :
    ∀ {x y}, NeutralValue x → NeutralValue y → r x y := by
  rw [unfold_meaning] at code
  induction code with
  | atom => exact fun _ _ => trivial
  | univ => exact fun x y => ⟨_,atom_code (w := opaqueWorld) trivial x y⟩
  | sigma _ _ _ _ _ _ dom fibers =>
    intro x y hx hy
    have a := dom (hx.applied (PairTerms.selector false)) (hy.applied (PairTerms.selector false))
    exact ⟨a,fibers _ _ a (hx.applied _) (hy.applied _)⟩
  | pi _ _ _ _ _ _ fibers =>
    intro f g hf hg x y xy
    exact fibers x y xy (hf.applied x) (hg.applied y)

abbrev symbols (n : Nat) : VEnv n := fun _ => EmptyCode

theorem symbol_environment {Γ : Ctx n} (formed : DependentRules.Formed u Γ) (ρ : Nat → Nat) :
    Envs ρ Γ (symbols n) (symbols n) := by
  induction formed with
  | empty => exact .empty
  | @ext m Γ A k l _ type env =>
    obtain ⟨r,code⟩ := at_universe.mp (fundamental type ρ env)
    have next := Envs.ext (A := A) env ⟨_,_,r,code,related_neutrals code symbol symbol⟩
    have same : push (symbols m) EmptyCode = symbols (m+1) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rwa [same] at next

theorem every_context (formed : DependentRules.Formed u Γ) (ρ : Nat → Nat) :
    ∃ σ, Envs ρ Γ σ σ := ⟨_,symbol_environment formed ρ⟩

theorem type_function_disjoint (formed : DependentRules.Formed u Γ) (asType : HasD u Γ t (.univ k l))
    (fn : HasD u Γ t (.pi A B)) : False := by
  obtain ⟨_,env⟩ := every_context formed (fun _ => 0)
  exact function_disjoint formed env asType fn

theorem type_strict_disjoint (formed : DependentRules.Formed u Γ) (asType : HasD u Γ t (.univ k l))
    (proof : HasD u Γ t P) (strict : HasD u Γ P (.univ .strict q)) : False := by
  obtain ⟨_,env⟩ := every_context formed (fun _ => 0)
  exact strict_disjoint formed env asType proof strict

theorem components_or_application (formed : DependentRules.Formed u Γ)
    (path : Path u Γ (.pi A B) (.pi R S)) :
    (Path u Γ A R ∧ Path u (.ext Γ A) B S) ∨ ApplicationCrossing u Γ A B (.pi A B) (.pi R S) := by
  obtain ⟨_,env⟩ := every_context formed (fun _ => 0)
  exact TypingShape.components_or_application formed env path

-- A conversion can run through arbitrary applications, strict equality or
-- eta. If its endpoints are universes their kind and levels nevertheless agree.
theorem universe_path (formed : DependentRules.Formed u Γ) (path : Path u Γ (.univ k l) (.univ j m)) :
    k = j ∧ ∀ η, denote η l = denote η m := by
  obtain ⟨σ,env⟩ := every_context formed (fun _ => 0)
  rcases path_image path env with core | ⟨rank,kind,r,code⟩
  · exact PiEquality.univ_injective core
  · rw [unfold_meaning] at code
    cases code with
    | sigma _ a _ _ _ _ => exact False.elim (PairTerms.sum_not_sort a.symm)
    | atom _ a _ => exact False.elim (opaqueWorld.noSort a)
    | pi a _ _ _ _ => exact False.elim (no_sort_pi a)
    | univ a b _ => exact PiEquality.univ_injective (a.trans b.symm)

theorem universe_not_product (formed : DependentRules.Formed u Γ) : ¬ Path u Γ (.univ k l) (.pi A B) := by
  intro path
  obtain ⟨σ,env⟩ := every_context formed (fun _ => 0)
  rcases path_image path env with core | ⟨rank,kind,r,code⟩
  · exact no_sort_pi core
  · rw [unfold_meaning] at code
    cases code with
    | sigma _ a _ _ _ _ => exact False.elim (PairTerms.sum_not_sort a.symm)
    | atom _ a _ => exact opaqueWorld.noSort a
    | pi a _ _ _ _ => exact no_sort_pi a
    | univ _ b _ => exact no_sort_pi b.symm

theorem universe_conversion (formed : DependentRules.Formed u Γ) (eq : EqD u Γ (.univ k l) (.univ j m) T) :
    k = j ∧ ∀ η, denote η l = denote η m :=
  universe_path formed (.atSort ((ContextualReduction.sort_origin formed (typed_sides eq).1).symm.equality eq))

theorem universe_formation (formed : DependentRules.Formed u Γ) (typed : HasD u Γ (.univ k l) (.univ j m)) :
    .relevant = j ∧ ∀ η, denote η (.next l) = denote η m :=
  universe_path formed (ContextualReduction.sort_origin formed typed)

theorem simple_products {Γ : Ctx n} (formed : DependentRules.Formed u Γ) (a b c d : Simple)
    (path : Path u Γ (.pi (a.term n) (b.term (n+1))) (.pi (c.term n) (d.term (n+1)))) :
    Equal (a.term n) (c.term n) ∧ Equal (b.term (n+1)) (d.term (n+1)) := by
  obtain ⟨σ,env⟩ := every_context formed (fun _ => 0)
  change Path u Γ ((a.arrow b).term n) ((c.arrow d).term n) at path
  rcases path_image path env with e|⟨_,_,_,code⟩
  · simp only [ProductReflection.Simple.term_sub] at e
    let send : Sub 1 n := fun _ => .univ .strict (.lit 0)
    have eq := e.subst send
    simp only [ProductReflection.Simple.term_sub] at eq
    exact PiEquality.pi_injective eq
  · simp only [ProductReflection.Simple.term_sub] at code
    exact PiEquality.pi_injective (reflect_with_points (fun _ h => ⟨_,related_neutrals h symbol symbol⟩)
      (.arrow a b) (.arrow c d) code n)

-- The same reserved syntax has different interpretations by design.
-- Closed consistency continues to use only the interpretation on the right.
theorem distinct_interpretations (ρ : Nat → Nat) :
    @At opaqueWorld ρ EmptyCode EmptyCode EmptyCode EmptyCode ∧
    ¬ @At closedWorld ρ EmptyCode EmptyCode EmptyCode EmptyCode :=
  ⟨⟨0,.strict,_,atom_code (w := opaqueWorld) trivial symbol symbol,trivial⟩,empty_elimination⟩

#print axioms every_context
#print axioms type_function_disjoint
#print axioms type_strict_disjoint
#print axioms components_or_application
#print axioms universe_path
#print axioms universe_not_product
#print axioms universe_conversion
#print axioms universe_formation
#print axioms simple_products
#print axioms distinct_interpretations
end Omega.Consistency.OpenContext
