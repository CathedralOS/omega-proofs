import PsiClosure

namespace Omega.Synchronization.Psi.Scopes

-- The surface tree retains independent control and continuation subtrees.
-- "scope:x body next" brackets a fresh activation with acquisition and
-- release of x. "repeat:n body next" runs n independent activations.
inductive Expr where
  | ret
  | acquire (x : Nat) (k : Expr)
  | release (x : Nat) (k : Expr)
  | publish (x : Nat) (k : Expr)
  | wait (x : Nat) (k : Expr)
  | callback (x : Nat) (body k : Expr)
  | irq (x : Nat) (body k : Expr)
  | attempt (x : Nat) (yes no : Expr)
  | scope (x : Nat) (body k : Expr)
  | times (n : Nat) (body k : Expr)

-- Compute this on the compact source tree before constructing copies.
def cost : Expr → Nat
  | .ret => 1
  | .acquire _ k | .release _ k | .publish _ k | .wait _ k => cost k + 1
  | .callback _ a b | .irq _ a b | .attempt _ a b => cost a + cost b + 1
  | .scope _ a b => cost a + cost b + 3
  | .times n a b => n * (cost a + 1) + cost b

def copies (body k : Nested.Code) : Nat → Nested.Code
  | 0 => k
  | n+1 => .callback 1 body (copies body k n)

def expand : Expr → Nested.Code
  | .ret => .ret
  | .acquire x k => .acquire x (expand k)
  | .release x k => .release x (expand k)
  | .publish x k => .publish x (expand k)
  | .wait x k => .wait x (expand k)
  | .callback x a b => .callback x (expand a) (expand b)
  | .irq x a b => .irq x (expand a) (expand b)
  | .attempt x a b => .attempt x (expand a) (expand b)
  | .scope x a b => .acquire x (.callback x (expand a) (.release x (expand b)))
  | .times n a b => copies (expand a) (expand b) n

private theorem copies_cost (a b : Nested.Code) (n : Nat) :
    Nested.nodes (copies a b n) = n * (Nested.nodes a + 1) + Nested.nodes b := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, Nested.nodes, ih, Nat.succ_mul]; omega

theorem cost_exact (e : Expr) : Nested.nodes (expand e) = cost e := by
  induction e <;> simp [expand, cost, Nested.nodes, copies_cost, *] <;> omega

private def build (trees : List Expr) (token : String) : Option (List Expr) := do
  if token = "return" then return .ret :: trees
  let [name, arg] := token.splitOn ":" | none
  guard (arg.utf8ByteSize ≤ 2)
  let x ← arg.toNat?
  guard (1 ≤ x ∧ x ≤ 15 ∧ toString x = arg)
  let a :: tail := trees | none
  match name with
  | "acquire" => return .acquire x a :: tail
  | "release" => return .release x a :: tail
  | "complete" => return .publish x a :: tail
  | "wait" => return .wait x a :: tail
  | _ =>
    let b :: rest := tail | none
    match name with
    | "try" => return .attempt x a b :: rest
    | "callback" => return .callback x a b :: rest
    | "irq" => return .irq x a b :: rest
    | "scope" => return .scope x a b :: rest
    | "repeat" => return .times x a b :: rest
    | _ => none

private def worker (line : String) : Option Expr := do
  let tokens := line.splitOn " "
  guard (tokens.length ≤ 64)
  let [tree] ← tokens.reverse.foldlM build [] | none
  return tree

def parse (source : ByteArray) : Option (List Expr) := do
  guard (source.size ≤ 16384)
  let text ← String.fromUTF8? source
  let lines := text.splitOn "\n"
  let rows := if lines.getLast? = some "" then lines.dropLast else lines
  guard (1 ≤ rows.length ∧ rows.length ≤ 16)
  rows.mapM worker

private def tokens : Nested.Code → List String
  | .ret => ["return"]
  | .acquire x k => s!"acquire:{x}" :: tokens k
  | .release x k => s!"release:{x}" :: tokens k
  | .publish x k => s!"complete:{x}" :: tokens k
  | .wait x k => s!"wait:{x}" :: tokens k
  | .callback x a b => s!"callback:{x}" :: (tokens a ++ tokens b)
  | .irq x a b => s!"irq:{x}" :: (tokens a ++ tokens b)
  | .attempt x a b => s!"try:{x}" :: (tokens a ++ tokens b)

def render (rows : List Nested.Code) : ByteArray :=
  (String.join (rows.map fun row => String.intercalate " " (tokens row) ++ "\n")).toUTF8

def fits (es : List Expr) := es.all fun e => decide (cost e ≤ 64)

def lower (source : ByteArray) : Option ByteArray := do
  let es ← parse source
  guard (fits es)
  let rows := es.map expand
  let reference := render rows
  guard (Nested.wellFormed rows ∧ Nested.reference? reference = some rows)
  return reference

theorem fits_exact (es : List Expr) :
    fits es = true ↔ ∀ row ∈ es.map expand, Nested.nodes row ≤ 64 := by
  simp [fits, cost_exact]

theorem lower_exact {source reference : ByteArray} :
    lower source = some reference ↔ ∃ es, parse source = some es ∧ fits es = true ∧
      Nested.wellFormed (es.map expand) = true ∧ reference = render (es.map expand) ∧
      Nested.reference? reference = some (es.map expand) := by
  constructor
  · intro ok
    obtain ⟨es, parsed, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, bound, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, checked, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj ok
    simp [guard, failure] at bound checked
    exact ⟨es, parsed, bound, checked.1, rfl, checked.2⟩
  · rintro ⟨es, parsed, bound, valid, rfl, exactRows⟩
    simp [lower, guard, parsed, bound, valid, exactRows]

theorem admission {a : V3.ProductionArtifact} {source : ByteArray} {k : V3.Kernel}
    (expanded : lower source = some a.input.source) (fmt : a.input.format = .nested)
    (checked : V3.start a = some k) :
    ∃ es, parse source = some es ∧ fits es = true ∧ k = V3.trees (es.map expand) ∧
      Nested.encode (es.map expand) = a.input.image.data.toList := by
  obtain ⟨es, parsed, bound, _, _, rows⟩ := lower_exact.mp expanded
  have identity := (V3.start_safe checked).1
  rw [V3.Identity, fmt] at identity
  obtain ⟨_, text, image, program⟩ := identity
  cases Option.some.inj (text.symm.trans rows)
  exact ⟨es, parsed, bound, program, image⟩

#print axioms cost_exact
#print axioms fits_exact
#print axioms lower_exact
#print axioms admission
end Omega.Synchronization.Psi.Scopes
