import Methods
import Family

namespace Omega.IotaFormation.Block
open Omega.Dependent Omega.IotaFormation.Minor Omega.FamilyType

-- The family model has native syntax for variables, declaration constants
-- at parameter levels, Pi and application. Other source leaves are supplied
-- as interpreted inputs, just as the original parameter/index types are.
def parameter : Level → Option Nat
  | .param k => some k
  | _ => none

def lower (leaf : Raw → Nat) : Raw → E
  | .var i => .var i
  | .global k ls => match ls.mapM parameter with
    | some args => .const k args
    | none => .domain (leaf (.global k ls))
  | .univ .relevant (.param k) => .sortParam k
  | .app f x => .app (lower leaf f) (lower leaf x)
  | .pi a b => .pi (lower leaf a) (lower leaf b)
  | t => .domain (leaf t)

theorem identity_constant (leaf : Raw → Nat) (k : Nat) (xs : List Nat) :
    lower leaf (.global k (xs.map Level.param)) = .const k xs := by
  have eq : (xs.map Level.param).mapM parameter = some xs := by
    induction xs <;> simp_all [List.mapM_cons,parameter]
  simp [lower,eq]

variable {V : Type u} (M : Model V) (leaf : Raw → Nat)
def value (env : List V) (raw : Raw) := M.den env (lower leaf raw)

-- Each argument is an inhabitant of the domain reached after the previous
-- arguments. The result type can depend on each supplied value.
inductive Inputs (env : List V) : V → List Raw → V → Prop where
  | nil : Inputs env A [] A
  | cons : M.mem A (value M leaf env x) → Inputs env (B (value M leaf env x)) xs C →
      Inputs env (M.Pi A B) (x :: xs) C

theorem apply_inputs (checked : Inputs M leaf env A xs B) (head : M.mem A (value M leaf env f)) :
    M.mem B (value M leaf env (spine f xs)) := by
  induction checked generalizing f with
  | nil => exact head
  | cons arg _ ih =>
    change M.mem _ (value M leaf env (spine (.app _ _) _))
    apply ih
    simpa only [value,lower,M.apply] using M.appTyped head arg

def GoalInputs (env : List V) (x : Goal) : Prop :=
  ∃ pTy fTy A B lvl,
    M.mem pTy (value M leaf env x.motive) ∧ Inputs M leaf env pTy x.indices (M.Pi A B) ∧
    M.mem fTy (value M leaf env x.majorHead) ∧ Inputs M leaf env fTy x.majorArgs A ∧
    B (value M leaf env (spine x.majorHead x.majorArgs)) = M.U lvl

theorem goal_code (ok : GoalInputs M leaf env x) : M.code (value M leaf env x.code) := by
  obtain ⟨pTy,fTy,A,B,lvl,p,ix,f,args,h⟩ := ok
  apply M.decode lvl
  rw [← h]
  simpa only [value,Goal.code,lower,M.apply] using
    M.appTyped (apply_inputs M leaf ix p) (apply_inputs M leaf args f)

def Local (env : List V) : Description → Prop
  | .field d => M.code (value M leaf env d)
  | .goal x => GoalInputs M leaf env x
  | .bind a b => Local env a ∧ ∀ v, M.mem (value M leaf env a.code) v → Local (env++[v]) b

theorem method_code (d : Description) (h : Local M leaf env d) :
    M.code (value M leaf env d.code) := by
  induction d generalizing env with
  | field => exact h
  | goal => exact goal_code M leaf h
  | bind a b ia ib =>
    change M.code (M.den env (.pi (lower leaf a.code) (lower leaf b.code)))
    rw [M.product]
    exact M.piCode (ia h.1) (fun x hx => ib (h.2 x hx))

def methods (base nm np lvl start : Nat) (cs : List Ctor) : List E :=
  (cs.zipIdx start).map fun (c,i) => lower leaf (generated base nm np i ((List.range lvl).map .param) c)

def Roster (env : List V) (base nm np lvl i : Nat) : List Ctor → Prop
  | [] => True
  | c :: cs =>
    let d := methodDesc base nm np i ((List.range lvl).map .param) c
    Local M leaf env d ∧ ∀ x, M.mem (value M leaf env d.code) x → Roster (env++[x]) base nm np lvl (i+1) cs

theorem methods_formed (base nm np lvl i : Nat) (cs : List Ctor) (env pre : List V)
    (h : Roster M leaf (env++pre) base nm np lvl i cs) :
    formed M (methods leaf base nm np lvl i cs) env pre := by
  induction cs generalizing i pre with
  | nil => trivial
  | cons c cs ih =>
    change _ ∧ _ at h
    simp only [methods,List.zipIdx_cons,List.map_cons,formed,generated_exact]
    refine ⟨method_code M leaf _ h.1, fun x hx => ?_⟩
    simpa only [methods,generated_exact] using ih (i+1) (pre++[x]) (by simpa using h.2 x hx)

-- All three parts use the same model. Each constructor's method is the term
-- produced by the Rust loop, and each recursive result uses its own motive.
theorem full_recursor_type (base lvl : Nat) (params idx : List E) (before after : List (List E))
    (cs : List Ctor) (hp : formed M params [] [])
    (hd : declarations M base lvl 0 params (before++idx::after))
    (locals : ∀ ps, arguments M params [] [] ps → ∀ motives,
      arguments M (rows base lvl params.length 0 (before++idx::after)) ps [] motives →
      Roster M leaf (ps++motives) base (before++idx::after).length params.length lvl 0 cs) :
    let members := before++idx::after
    let ms := methods leaf base members.length params.length lvl 0 cs
    M.code (M.den [] (builtOuter params (rows base lvl params.length 0 members) ms
      (builtTail base before.length lvl params.length members.length cs.length idx))) := by
  dsimp only
  have size : (methods leaf base (before++idx::after).length params.length lvl 0 cs).length = cs.length := by
    simp [methods]
  rw [←size]
  apply generated_formation M _ _ _ _ _ _ _ hp hd
  intro ps p vs v
  exact methods_formed M leaf _ _ _ _ _ cs (ps++vs) [] (by simpa using locals ps p vs v)

#print axioms identity_constant
#print axioms goal_code
#print axioms method_code
#print axioms methods_formed
#print axioms full_recursor_type
end Omega.IotaFormation.Block
