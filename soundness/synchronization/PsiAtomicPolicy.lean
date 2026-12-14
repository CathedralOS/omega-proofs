import PsiHostedRows

namespace Omega.Synchronization.Compiler.AtomicPolicy
open Serial Hosted Hosted.Link Hosted.Gate
open NativeInput (Input)

-- Each producer supplies the load and store sets, followed by one
-- failure set for each success order in wire order.
abbrev Matrix := List (List Nat)

def reference : Matrix :=
  [[1,2,5], [1,3,5], [1], [1,2], [1], [1,2], [1,2,5]]

inductive Order where
  | relaxed | receive | publish | both | global
  deriving DecidableEq

def code : Order → Nat
  | .relaxed => 1
  | .receive => 2
  | .publish => 3
  | .both => 4
  | .global => 5

-- An unsuccessful exchange is a read. It cannot publish, and any
-- receive or global ordering must be provided by the success case.
def legal (a : Access) (order failure : Order) : Bool :=
  match a with
  | .load => order != .publish && order != .both
  | .store => order != .receive && order != .both
  | .swap | .modify => true
  | .compare | .once =>
    match failure with
    | .relaxed => true
    | .receive => order == .receive || order == .both || order == .global
    | .global => order == .global
    | _ => false

def classify (m : Matrix) (a : Access) (order failure : Order) : Input :=
  let permits := fun i o => (m[i]?.getD []).contains (code o)
  let ok := match a with
    | .load => permits 0 order
    | .store => permits 1 order
    | .swap | .modify => true
    | .compare | .once => permits (1 + code order) failure
  if ok then .atomic a else .other 255

def review (m : Matrix) : Bool := decide (m = reference)

theorem exact_policy {m} (ok : review m = true) (a : Access) (o f : Order) :
    classify m a o f = if legal a o f then .atomic a else .other 255 := by
  have h : m = reference := of_decide_eq_true ok
  subst m
  cases a <;> cases o <;> cases f <;> rfl

theorem producers_agree {rust selfHost} (r : review rust = true) (s : review selfHost = true)
    (a : Access) (o f : Order) :
    classify rust a o f = classify selfHost a o f := by
  rw [exact_policy r, exact_policy s]

theorem illegal_refused {m a o f} (ok : review m = true) (bad : legal a o f = false)
    {strict captured rows q bs offers catalog table live fact} {p : Installation}
    (same : captured = true → List.map NativeInput.boundRow rows = p.bodies.flatMap Body.rows)
    (present : (classify m a o f, fact) ∈ rows) :
    route strict captured rows q bs offers catalog table p live = .refused := by
  rw [exact_policy ok, bad, ite_eq_right Bool.false_ne_true] at present
  exact forced_refusal same present (.inr rfl)

#print axioms exact_policy
#print axioms producers_agree
#print axioms illegal_refused
end Omega.Synchronization.Compiler.AtomicPolicy
