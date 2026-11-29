import Methods
import Assembly

namespace Omega.IotaFormation.Minor
open Omega.Dependent Omega.Iota.Assembly Omega.IotaHypothesis

-- A demand is a local typing obligation for one operand. For an ordinary
-- field it is restricted to that field's value. For a recursive call the
-- predicate specifies the term computed for that particular child.
def Demands (u : Nat) (live : Globals m) (Δ : Ctx m) (g : Globals n) (s : Sub n m) :
    List Raw → List (Raw → Prop) → Prop
  | [], [] => True
  | r :: rs, p :: ps => ∃ A, decode g r = some A ∧ ∀ raw, p raw →
      ∃ a, decode live raw = some a ∧ HasType u Δ a (sub s A) ∧
        Demands u live Δ (weaken g) (Fin.cases a s) rs ps
  | _, _ => False

inductive Matches : List (Raw → Prop) → List Raw → Prop where
  | nil : Matches [] []
  | cons : p x → Matches ps xs → Matches (p :: ps) (x :: xs)

theorem Matches.append (h : Matches ps xs) (k : Matches qs ys) :
    Matches (ps++qs) (xs++ys) := by
  induction h with
  | nil => exact k
  | cons hx _ ih => exact .cons hx ih

def exactly (x : Raw) : Raw → Prop := fun y => y=x
theorem fields_match (xs : List Raw) : Matches (xs.map exactly) xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

theorem checked_inputs {n : Nat} {g : Globals n} {s : Sub n m} {T : Tm n}
    (supplied : Matches ps vs) (demands : Demands u live Δ g s ds ps)
    (decl : decode g (wrap ds b) = some T) :
    ∃ xs C, vs.mapM (decode live) = some xs ∧ Supplies u Δ g s ds b xs C := by
  induction supplied generalizing n ds with
  | nil =>
    cases ds with
    | nil => exact ⟨[],_,rfl,.done decl⟩
    | cons => contradiction
  | @cons p ps vs x hx tail ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨A,hd,use⟩ := demands
      obtain ⟨a,hx',ty,more⟩ := use x hx
      change decode g (.pi d (wrap ds b)) = some T at decl
      cases hB : decode (weaken g) (wrap ds b) with
      | none => simp [decode,hd,hB] at decl
      | some B =>
        obtain ⟨xs,C,read,checked⟩ := ih more hB
        exact ⟨a::xs,C,by simp [List.mapM_cons,hx',read],.next hd ty checked⟩

def record (f : RecField) : Record Raw := ⟨f.target,⟨f.position,f.binders,f.indices⟩⟩

theorem children_match (o : Ops Raw Level) (l : Layout) (args fields : List Raw) (us : List Level)
    (rs : List RecField) (fits : ∀ f ∈ rs, f.binders.length < 2^32)
    (ok : (rs.map record).mapM (child o Raw.global l args fields us) = some hs) :
    Matches (rs.map (fun f => CanonicalChild o Raw.global l args fields us (record f))) hs := by
  induction rs generalizing hs with
  | nil => cases Option.some.inj ok; exact .nil
  | cons f fs ih =>
    simp only [List.map_cons,List.mapM_cons] at ok
    cases first : child o Raw.global l args fields us (record f) with
    | none => simp [first] at ok
    | some x =>
      cases tail : (fs.map record).mapM (child o Raw.global l args fields us) with
      | none => simp [first,tail] at ok
      | some ys =>
        simp [first,tail] at ok
        subst hs
        exact .cons (child_exact _ _ _ _ _ _ _ (fits f (.head _)) first)
          (ih (fun y hy => fits y (.tail _ hy)) tail)

-- The resulting type is the generated output motive specialized with the
-- fields and child proofs returned by this very reduction. The method's type
-- comes from its declaration and the already supplied prefix substitution.
theorem successful_method (o : Ops Raw Level) (apps : o.app = Raw.app)
    (l : Layout) (ctor : Ctor) (c : Nat) (valid : c < l.minors)
    (levels us : List Level) (args fields : List Raw) (rules : List (List (Record Raw)))
    (atRule : rules[c]? = some (ctor.recs.map record))
    (fits : ∀ f ∈ ctor.recs, f.binders.length < 2^32)
    (atMethod : args[l.params+l.mutual+c]? = some method)
    (decl : decode g (generated l.base l.mutual l.params c levels ctor) = some T)
    (methodTerm : decode live method = some fn) (methodType : HasType u Δ fn (sub s T))
    (localTypes : Demands u live Δ g s
      (fieldDomains l.mutual c ctor ++ (hypotheses l.mutual c ctor).map Description.code)
      (fields.map exactly ++ ctor.recs.map (fun f => CanonicalChild o Raw.global l args fields us (record f))))
    (ok : reduce o Raw.global l args fields us rules c = some out) :
    ∃ hs xs C t, (ctor.recs.map record).mapM (child o Raw.global l args fields us) = some hs ∧
      (fields++hs).mapM (decode live) = some xs ∧ decode live out = some t ∧
      Supplies u Δ g s (fieldDomains l.mutual c ctor ++ (hypotheses l.mutual c ctor).map Description.code)
        (finalGoal l.base l.mutual l.params c levels ctor).code xs C ∧ HasType u Δ t C := by
  rw [result_exact _ _ _ _ _ _ _ _ valid,atRule,atMethod] at ok
  cases hh : (ctor.recs.map record).mapM (child o Raw.global l args fields us) with
  | none => simp [hh] at ok
  | some hs =>
    simp [hh,apps] at ok
    rw [generated_exact] at decl
    simp [methodDesc,binds_code,Description.code,List.map_map,Function.comp_def] at decl
    have values := (fields_match fields).append (children_match _ _ _ _ _ _ fits hh)
    obtain ⟨xs,C,read,checked⟩ := checked_inputs values localTypes decl
    have outEq : spine method (fields++hs) = out := by simpa [spine] using ok
    exact ⟨hs,xs,C,_,rfl,read,outEq ▸ decode_spine live method (fields++hs) methodTerm read,
      checked,specialize checked decl methodType⟩

#print axioms checked_inputs
#print axioms children_match
#print axioms successful_method
end Omega.IotaFormation.Minor
