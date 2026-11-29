import Declarative

namespace Omega.FormationTyping.Declarative
open Omega.Dependent

/-- A context extends only by a domain that has a universe in its prefix. -/
inductive Formed (u : Nat) : {n : Nat} → Ctx n → Prop where
  | empty : Formed u .empty
  | ext : Formed u Γ → Derives u Γ A (.univ k l) → Formed u (.ext Γ A)

/-- Conversion takes scope for its result from the checked target type. -/
theorem Derives.scope (typed : Derives u Γ t T) (ctx : ContextScoped u Γ) :
    Scoped u t ∧ Scoped u T := by
  induction typed with
  | var i => exact ⟨trivial,ctx i⟩
  | sort h => exact ⟨h,h⟩
  | pi _ _ dom cod =>
    obtain ⟨a,al⟩ := dom ctx
    obtain ⟨b,bl⟩ := cod (scoped_ext ctx a)
    exact ⟨⟨a,b⟩,al,bl⟩
  | lam _ _ _ dom cod val =>
    have a := (dom ctx).1
    have ext := scoped_ext ctx a
    exact ⟨⟨a,(val ext).1⟩,a,(cod ext).1⟩
  | app _ _ fn arg =>
    obtain ⟨f,_,b⟩ := fn ctx
    have a := (arg ctx).1
    exact ⟨⟨f,a⟩,scoped_sub _ _ b (Fin.cases a (fun _ => trivial))⟩
  | convert _ _ _ term target => exact ⟨(term ctx).1,(target ctx).1⟩

theorem Formed.scope (ctx : Formed u Γ) : ContextScoped u Γ := by
  induction ctx with
  | empty => exact fun i => Fin.elim0 i
  | ext _ domain ih => exact scoped_ext ih (domain.scope ih).1

theorem of_original (ctx : WellFormed u Γ) : Formed u Γ := by
  induction ctx with
  | empty => exact .empty
  | ext _ domain ih => exact .ext ih (from_original domain ih.scope)

abbrev Sorted (u : Nat) (Γ : Ctx n) (T : Tm n) : Prop := ∃ k l, Derives u Γ T (.univ k l)

private theorem weaken_sorted {Γ : Ctx n} (typed : Sorted u Γ T) (A : Tm n) :
    Sorted u (.ext Γ A) (wk T) := by
  obtain ⟨k,l,typing⟩ := typed
  exact ⟨k,l,rename typing Fin.succ (.ext Γ A) (fun _ => rfl)⟩

theorem Formed.lookup {Γ : Ctx n} (ctx : Formed u Γ) (i : Fin n) : Sorted u Γ (Γ.get i) := by
  induction ctx with
  | empty => exact Fin.elim0 i
  | ext _ domain ih =>
    exact Fin.cases (weaken_sorted ⟨_,_,domain⟩ _) (fun j => weaken_sorted (ih j) _) i

private def PiParts (u : Nat) (Γ : Ctx n) : Tm n → Prop
  | .pi A B => Sorted u Γ A ∧ Sorted u (.ext Γ A) B
  | _ => True

private theorem pi_generation (typed : Derives u Γ t T) : PiParts u Γ t := by
  induction typed with
  | pi a b _ _ => exact ⟨⟨_,_,a⟩,⟨_,_,b⟩⟩
  | convert _ _ _ original _ => exact original
  | var | sort | app | lam => trivial

/-- If a Pi has a type, each binder component is sorted in its own scope.
    Conversion may change the Pi's assigned type while preserving its syntax. -/
theorem pi_parts (typed : Derives u Γ (.pi A B) T) :
    Sorted u Γ A ∧ Sorted u (.ext Γ A) B := pi_generation typed

/-- Every assigned type has a universe in a formed context. Applications
    instantiate the codomain of the function's actual Pi at the checked argument. -/
theorem regularity (ctx : Formed u Γ) (typed : Derives u Γ t T) : Sorted u Γ T := by
  induction typed with
  | var i => exact ctx.lookup i
  | sort ok => exact ⟨_,_,.sort ok⟩
  | pi dom cod _ _ =>
    exact ⟨_,_,.sort ⟨(dom.scope ctx.scope).2,(cod.scope (.ext ctx dom : Formed _ _).scope).2⟩⟩
  | lam dom cod _ _ _ _ => exact ⟨_,_,.pi dom cod⟩
  | app _ arg fn _ =>
    obtain ⟨_,_,typedPi⟩ := fn ctx
    obtain ⟨k,l,cod⟩ := (pi_parts typedPi).2
    exact ⟨k,l,applied_family cod arg⟩
  | convert _ _ target _ _ => exact ⟨_,_,target⟩

theorem lambda_of_inferred (ctx : Formed u Γ) (domain : Derives u Γ A (.univ kd i))
    (body : Derives u (.ext Γ A) t B) : Derives u Γ (.lam A t) (.pi A B) := by
  obtain ⟨_,_,cod⟩ := regularity (.ext ctx domain) body
  exact .lam domain cod body

#print axioms Derives.scope
#print axioms Formed.scope
#print axioms of_original
#print axioms Formed.lookup
#print axioms pi_parts
#print axioms regularity
#print axioms lambda_of_inferred
end Omega.FormationTyping.Declarative
