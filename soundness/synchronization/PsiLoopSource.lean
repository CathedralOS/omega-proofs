import PsiCallSource

namespace Omega.Synchronization.Compiler.LoopSource

inductive Flow where
  | done
  | goto (name : String)
  | op (helper : String) (next : Flow)
  | branch (yes no : Flow)
  deriving Repr, DecidableEq

structure State where
  name : String
  flow : Flow
  deriving Repr, DecidableEq

/- Only the vocabulary below can contribute to the projected call tree.
   All data parameters are local wrapping u64 values. No variable can
   stand for a call target. The projection forgets values and retains
   both outcomes of each conditional, including short circuiting. -/
inductive Arg where
  | var (x : String)
  | cast (n : UInt64)
  | shr (x : String) (n : Fin 64)
  | add (x : String) (n : UInt64)
  | mulAdd (x : String) (m n : UInt64)

inductive Test where
  | le (x : String) (n : UInt64)
  | ne (x : String) (n : UInt64)
  | lt (x : String) (n : UInt64)
  | maskedEq (x : String) (mask n : UInt64)
  | gt (x y : String)

inductive Condition where
  | one (a : Test)
  | both (a b : Test)

structure Jump where
  target : String
  args : List Arg

inductive Body where
  | done
  | go (j : Jump)
  | choose (condition : Condition) (yes no : Jump)

structure Decl where
  name : String
  params : List String
  body : Body

structure Program where
  start : Jump
  locals : List Decl

def Arg.wrap (arg : Arg) (next : Flow) : Flow :=
  match arg with
  | .var _ | .cast _ => next
  | .shr .. => .op "Wrapping::shr_plain" next
  | .add .. => .op "Wrapping::add_plain_right" next
  | .mulAdd .. => .op "Wrapping::mul_plain_right" (.op "Wrapping::add_plain_right" next)

def Test.flow (t : Test) (yes no : Flow) : Flow :=
  let next := Flow.branch yes no
  match t with
  | .le .. => .op "Wrapping::le_plain_right" next
  | .ne .. => .op "Wrapping::ne_plain_right" next
  | .lt .. => .op "Wrapping::lt_plain_right" next
  | .maskedEq .. => .op "Wrapping::bitand_plain_right" (.op "Wrapping::eq_plain_right" next)
  | .gt .. => .op "Wrapping::gt" next

def Condition.flow (c : Condition) (yes no : Flow) : Flow :=
  match c with
  | .one a => a.flow yes no
  | .both a b => a.flow (b.flow yes no) no

def Jump.flow (j : Jump) : Flow := j.args.foldr Arg.wrap (.goto j.target)

def Body.flow : Body → Flow
  | .done => .done
  | .go j => j.flow
  | .choose c yes no => c.flow yes.flow no.flow

def project (p : Program) : List State :=
  ⟨"main", p.start.flow⟩ :: p.locals.map fun d => ⟨d.name, d.body.flow⟩

-- Resolve every declaration, including unreachable siblings. The root has
-- no variables. Parameters may only be used in their own declaration.
def fresh (x : String) : Bool :=
  CallSource.identifier x &&
  !(["_", "main", "numeric_policy", "Wrapping", "omega", "terminates", "in", "result",
     "bool", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64",
     "i128", "isize", "f32", "f64"] : List String).contains x

def Arg.vars : Arg → List String
  | .cast _ => []
  | .var x | .shr x _ | .add x _ | .mulAdd x _ _ => [x]

def Test.vars : Test → List String
  | .le x _ | .ne x _ | .lt x _ | .maskedEq x _ _ => [x]
  | .gt x y => [x, y]

def Condition.vars : Condition → List String
  | .one a => a.vars
  | .both a b => a.vars ++ b.vars

def Body.vars : Body → List String
  | .choose c .. => c.vars
  | _ => []

def Body.jumps : Body → List Jump
  | .done => []
  | .go j => [j]
  | .choose _ yes no => [yes, no]

def Resolved (locals : List Decl) (params : List String) (j : Jump) : Prop :=
  (∃ d ∈ locals, d.name = j.target ∧ d.params.length = j.args.length) ∧
  ∀ a ∈ j.args, ∀ x ∈ a.vars, x ∈ params

instance (ds ps j) : Decidable (Resolved ds ps j) := by unfold Resolved; infer_instance

def WellFormed (p : Program) : Prop :=
  p.locals ≠ [] ∧ (p.locals.map Decl.name).Nodup ∧ Resolved p.locals [] p.start ∧
  ∀ d ∈ p.locals, fresh d.name = true ∧ d.params.Nodup ∧
    (∀ x ∈ d.params, fresh x = true ∧ x ∉ p.locals.map Decl.name) ∧
    (∀ x ∈ d.body.vars, x ∈ d.params) ∧
    (∀ j ∈ d.body.jumps, Resolved p.locals d.params j)

instance (p) : Decidable (WellFormed p) := by unfold WellFormed; infer_instance

abbrev Tokens := List String

-- ASCII only. Maximal words and contiguous operators are delimited before
-- dropping whitespace and // comments. In particular '+|' is a distinct
-- saturating operator and cannot be the '+' of a domain cast followed by '|'.
private def flush (word : List Char) (acc : Tokens) :=
  if word.isEmpty then acc else String.ofList word.reverse :: acc

private def lex (input : List Char) (line : Bool) (word : List Char) (acc : Tokens) :
    Option Tokens :=
  match line, input with
  | _, [] => some (flush word acc).reverse
  | true, c :: cs => lex cs (c != '\n') [] acc
  | false, '/' :: '/' :: cs => lex cs true [] (flush word acc)
  | false, '+' :: '|' :: _ | false, '/' :: '*' :: _ => none
  | false, ':' :: ':' :: cs => lex cs false [] ("::" :: flush word acc)
  | false, '-' :: '>' :: cs => lex cs false [] ("->" :: flush word acc)
  | false, '<' :: '=' :: cs => lex cs false [] ("<=" :: flush word acc)
  | false, '!' :: '=' :: cs => lex cs false [] ("!=" :: flush word acc)
  | false, '=' :: '=' :: cs => lex cs false [] ("==" :: flush word acc)
  | false, '&' :: '&' :: cs => lex cs false [] ("&&" :: flush word acc)
  | false, '>' :: '>' :: cs => lex cs false [] (">>" :: flush word acc)
  | false, '?' :: cs =>
    if String.ofList word.reverse = "terminates" then lex cs false [] ("terminates?" :: acc)
    else none
  | false, c :: cs =>
    if c.isAlphanum || c == '_' then lex cs false (c :: word) acc
    else if " \t\n".contains c then lex cs false [] (flush word acc)
    else if "./;(){}|:,+*&<>".contains c then
      lex cs false [] (String.singleton c :: flush word acc)
    else none
termination_by input.length

def tokens (source : ByteArray) : Option Tokens := do
  let bytes := source.data.toList
  guard (bytes.all fun b => b == 9 || b == 10 || (32 ≤ b && b ≤ 126))
  lex (bytes.map fun b => Char.ofNat b.toNat) false [] []

private def policy := ["|", "numeric_policy", "|", "::", "Wrapping"]
private def opening := ["use", "{", "omega", "}", "/", "language", "/", "core", "/",
  "numeric", "/", "numeric_policy", ".", "omg", ";", "machine", "main", "(", ")",
  "terminates?", "{", "transition", "{", "_", "->"]

private def commaList (xs : List Tokens) : Tokens :=
  ["("] ++ (xs.intersperse [","]).flatten ++ [")"]

def Arg.render : Arg → Tokens
  | .var x => [x]
  | .cast n => [toString n, "as", "+"] ++ policy
  | .shr x n => [x, ">>", toString n.val]
  | .add x n => [x, "+", toString n]
  | .mulAdd x m n => [x, "*", toString m, "+", toString n]

def Test.render : Test → Tokens
  | .le x n => [x, "<=", toString n]
  | .ne x n => [x, "!=", toString n]
  | .lt x n => [x, "<", toString n]
  | .maskedEq x m n => [x, "&", toString m, "==", toString n]
  | .gt x y => [x, ">", y]

def Condition.render : Condition → Tokens
  | .one a => a.render
  | .both a b => a.render ++ ["&&"] ++ b.render

def Jump.render (j : Jump) : Tokens := j.target :: commaList (j.args.map Arg.render)

def Body.render : Body → Tokens
  | .done => []
  | .go j => ["transition", "{", "_", "->"] ++ j.render ++ ["}"]
  | .choose c yes no => ["transition"] ++ c.render ++ ["{", "true", "->"] ++
      yes.render ++ [",", "_", "->"] ++ no.render ++ ["}"]

def Decl.render (d : Decl) : Tokens :=
  ["machine", d.name] ++ commaList (d.params.map fun x => [x, ":", "u64", "in"] ++ policy) ++
    ["terminates?", "{"] ++ d.body.render ++ ["}"]

def render (p : Program) : Tokens :=
  opening ++ p.start.render ++ ["}"] ++ p.locals.flatMap Decl.render ++ ["}"]

-- The proposal is only a search procedure. A second, independent check
-- requires equality with the complete rendering, including the last token.
private def literal (s : String) : Option UInt64 := do
  guard (s.length ≤ 20)
  let n ← s.toNat?
  guard (n < 18446744073709551616)
  return n.toUInt64

private def arg? : Tokens → Option Arg
  | [x] => some (.var x)
  | n :: "as" :: "+" :: rest => do
    guard (rest = policy)
    return .cast (← literal n)
  | [x, ">>", n] => do
    let count := (← literal n).toNat
    if h : count < 64 then return .shr x ⟨count, h⟩ else none
  | [x, "+", n] => do return .add x (← literal n)
  | [x, "*", m, "+", n] => do return .mulAdd x (← literal m) (← literal n)
  | _ => none

private def test? : Tokens → Option Test
  | [x, "<=", n] => do return .le x (← literal n)
  | [x, "!=", n] => do return .ne x (← literal n)
  | [x, "<", n] => do return .lt x (← literal n)
  | [x, "&", m, "==", n] => do return .maskedEq x (← literal m) (← literal n)
  | [x, ">", y] => some (.gt x y)
  | _ => none

private def condition? (ts : Tokens) : Option Condition :=
  match ts.splitOn "&&" with
  | [a] => do return .one (← test? a)
  | [a, b] => do return .both (← test? a) (← test? b)
  | _ => none

private def param? : Tokens → Option String
  | x :: ":" :: "u64" :: "in" :: rest => do
    guard (rest = policy)
    return x
  | _ => none

private def items? {α : Type} (read : Tokens → Option α) (ts : Tokens) :
    Option (List α × Tokens) := do
  let (items, ")" :: rest) := ts.span (· != ")") | none
  if items.isEmpty then return ([], rest)
  return (← (items.splitOn ",").mapM read, rest)

private def jump? : Tokens → Option (Jump × Tokens)
  | target :: "(" :: ts => do
    let (args, rest) ← items? arg? ts
    return (⟨target, args⟩, rest)
  | _ => none

private def body? : Tokens → Option (Body × Tokens)
  | "}" :: ts => some (.done, ts)
  | "transition" :: "{" :: "_" :: "->" :: ts => do
    let (j, "}" :: "}" :: rest) ← jump? ts | none
    return (.go j, rest)
  | "transition" :: ts => do
    let (test, "{" :: "true" :: "->" :: ts) := ts.span (· != "{") | none
    let cond ← condition? test
    let (yes, "," :: "_" :: "->" :: ts) ← jump? ts | none
    let (no, "}" :: "}" :: rest) ← jump? ts | none
    return (.choose cond yes no, rest)
  | _ => none

private def locals? : Nat → Tokens → Option (List Decl)
  | _, ["}"] => some []
  | n + 1, "machine" :: name :: "(" :: ts => do
    let (params, "terminates?" :: "{" :: ts) ← items? param? ts | none
    let (body, rest) ← body? ts
    return ⟨name, params, body⟩ :: (← locals? n rest)
  | _, _ => none

private def propose (ts : Tokens) : Option Program := do
  let (start, "}" :: ts) ← jump? (ts.drop opening.length) | none
  return ⟨start, ← locals? ts.length ts⟩

def parse (source : ByteArray) : Option (List State) := do
  let ts ← tokens source
  let p ← propose ts
  guard (ts = render p ∧ WellFormed p)
  return project p

theorem exact {source : ByteArray} {states : List State} (ok : parse source = some states) :
    ∃ p, tokens source = some (render p) ∧ WellFormed p ∧ states = project p := by
  obtain ⟨ts, read, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, valid, result⟩ := Option.bind_eq_some_iff.mp rest
  have h : ts = render p ∧ WellFormed p := by simpa [guard, failure] using valid
  exact ⟨p, h.1 ▸ read, h.2, (Option.some.inj result).symm⟩

theorem reject {source : ByteArray}
    (outside : ¬∃ p, tokens source = some (render p) ∧ WellFormed p) : parse source = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro _ ok
  obtain ⟨p, read, wf, _⟩ := exact ok
  exact outside ⟨p, read, wf⟩

theorem Resolved.unique {ds : List Decl} {params : List String} {j : Jump}
    (ok : Resolved ds params j) (nd : (ds.map Decl.name).Nodup) :
    ∃ d ∈ ds, d.name = j.target ∧ d.params.length = j.args.length ∧
      ∀ other ∈ ds, other.name = j.target → other = d := by
  obtain ⟨d, mem, target, arity⟩ := ok.1
  refine ⟨d, mem, target, arity, ?_⟩
  intro other hit matchesTarget
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hit
  have hi' : i < (ds.map Decl.name).length := by simpa using hi
  have hk' : k < (ds.map Decl.name).length := by simpa using hk
  have eq : (ds.map Decl.name)[k] = (ds.map Decl.name)[i] := by
    rw [List.getElem_map, List.getElem_map, matchesTarget, target]
  cases nd.getElem_inj.mp eq
  rfl

private theorem not_main {x : String} (ok : fresh x = true) : x ≠ "main" := by
  intro same
  rw [same] at ok
  exact (by decide : fresh "main" ≠ true) ok

private theorem project_names (p : Program) :
    (project p).map State.name = "main" :: p.locals.map Decl.name := by
  simp only [project, List.map_cons, List.map_map]
  rfl

theorem unique_names {source : ByteArray} {states : List State} (ok : parse source = some states) :
    (states.map State.name).Nodup := by
  obtain ⟨p, _, ⟨_, nd, _, locals⟩, rfl⟩ := exact ok
  rw [project_names, List.nodup_cons]
  refine ⟨?_, nd⟩
  intro found
  obtain ⟨d, mem, eq⟩ := List.mem_map.mp found
  exact not_main (locals d mem).1 eq

def destinations : Flow → List String
  | .done => []
  | .goto name => [name]
  | .op _ next => destinations next
  | .branch yes no => destinations yes ++ destinations no

private theorem jump_dest (j : Jump) : destinations j.flow = [j.target] := by
  unfold Jump.flow
  induction j.args with
  | nil => rfl
  | cons a _ ih => cases a <;> exact ih

private theorem test_dest (t : Test) (yes no : Flow) :
    destinations (t.flow yes no) = destinations yes ++ destinations no := by cases t <;> rfl

private theorem condition_dest (x : String) (c : Condition) (yes no : Flow) :
    x ∈ destinations (c.flow yes no) ↔ x ∈ destinations yes ∨ x ∈ destinations no := by
  cases c <;> simp [Condition.flow, test_dest]

private theorem body_dest (x : String) (b : Body) :
    x ∈ destinations b.flow ↔ ∃ j ∈ b.jumps, j.target = x := by
  cases b <;> simp [Body.flow, Body.jumps, destinations, condition_dest, jump_dest, eq_comm]

-- Every edge in the projected state machine leads to a local declaration.
-- The only extra calls arise from the fixed operator cases of Arg and Test.
theorem closed {source : ByteArray} {states : List State} {s : State} {x : String}
    (ok : parse source = some states) (mem : s ∈ states) (edge : x ∈ destinations s.flow) :
    x ≠ "main" ∧ x ∈ states.map State.name := by
  obtain ⟨p, _, ⟨_, _, start, locals⟩, rfl⟩ := exact ok
  have hit : x ∈ p.locals.map Decl.name := by
    rcases List.mem_cons.mp mem with rfl | localState
    · obtain ⟨d, hd, name, _⟩ := start.1
      have eq : x = p.start.target := by simpa [jump_dest] using edge
      exact List.mem_map.mpr ⟨d, hd, name.trans eq.symm⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp localState
      obtain ⟨j, hj, eq⟩ := (body_dest x d.body).mp edge
      obtain ⟨_, _, _, _, resolved⟩ := locals d hd
      obtain ⟨target, found, name, _⟩ := (resolved j hj).1
      exact List.mem_map.mpr ⟨target, found, name.trans eq⟩
  rw [project_names]
  refine ⟨?_, List.mem_cons_of_mem _ hit⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hit
  exact not_main (locals d hd).1

#print axioms exact
#print axioms reject
#print axioms Resolved.unique
#print axioms unique_names
#print axioms closed

end Omega.Synchronization.Compiler.LoopSource
