namespace Omega.Synchronization.Compiler.RustCursor

inductive Position where
  | operation (index : Nat)
  | terminator
  | invalid
  deriving DecidableEq, Repr

def position (activeMachine activeBlock nextOperation machine block operationCount : Nat) : Position :=
  if activeMachine != machine || activeBlock != block || nextOperation > operationCount then .invalid
  else if nextOperation == operationCount then .terminator
  else .operation nextOperation

-- A closed Rust fragment with a fixed signature. Machine and block IDs
-- are u64. Only usize expressions can supply the operation index.
inductive Key where
  | activeMachine | activeBlock | machine | block
  deriving DecidableEq

inductive Index where
  | nextOperation | operationCount
  deriving DecidableEq

inductive Relation where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq

structure Test (α : Type) where
  left : α
  relation : Relation
  right : α
  deriving DecidableEq

inductive Result where
  | operation (index : Index)
  | terminator
  | invalid
  deriving DecidableEq

structure Selector where
  first : Test Key
  second : Test Key
  limit : Test Index
  reject : Result
  last : Test Index
  terminal : Result
  ordinary : Result
  deriving DecidableEq

def required : Selector :=
  ⟨⟨.activeMachine,.ne,.machine⟩, ⟨.activeBlock,.ne,.block⟩,
   ⟨.nextOperation,.gt,.operationCount⟩, .invalid,
   ⟨.nextOperation,.eq,.operationCount⟩, .terminator, .operation .nextOperation⟩

def Key.name : Key → String
  | .activeMachine => "active_machine"
  | .activeBlock => "active_block"
  | .machine => "machine"
  | .block => "block"

def Index.name : Index → String
  | .nextOperation => "next_operation"
  | .operationCount => "operation_count"

def Relation.name : Relation → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def Test.render (t : Test α) (name : α → String) :=
  name t.left ++ " " ++ t.relation.name ++ " " ++ name t.right

def Result.render : Result → String
  | .operation i => "Position::Operation(" ++ i.name ++ ")"
  | .terminator => "Position::Terminator"
  | .invalid => "Position::Invalid"

-- The byte comparison below covers comments, attributes, parameter
-- widths and order, branch structure, all expressions and end of file.
private def signature :=
  "// The terminator occupies exactly one position after the last operation.\n" ++
  "// A stale position must fail before metering or dispatch.\n" ++
  "pub(super) enum Position {\n    Operation(usize),\n    Terminator,\n    Invalid,\n}\n\n" ++
  "#[inline]\npub(super) fn position(\n" ++
  "    active_machine: u64,\n    active_block: u64,\n    next_operation: usize,\n" ++
  "    machine: u64,\n    block: u64,\n    operation_count: usize,\n) -> Position {\n"

def Selector.render (p : Selector) : ByteArray :=
  (signature ++ "    if " ++ p.first.render Key.name ++ " || " ++
   p.second.render Key.name ++ " || " ++ p.limit.render Index.name ++ " {\n        " ++
   p.reject.render ++ "\n    } else if " ++ p.last.render Index.name ++ " {\n        " ++
   p.terminal.render ++ "\n    } else {\n        " ++ p.ordinary.render ++ "\n    }\n}\n").toUTF8

private def readKey (s : String) : Option Key :=
  [Key.activeMachine,.activeBlock,.machine,.block].find? fun k => k.name == s

private def readIndex (s : String) : Option Index :=
  [Index.nextOperation,.operationCount].find? fun i => i.name == s

private def readResult (s : String) : Option Result :=
  [Result.operation .nextOperation,.operation .operationCount,.terminator,.invalid].find?
    fun r => r.render == s.trimAscii.toString

private def readTest (atom : String → Option α) (left op right : String) : Option (Test α) := do
  let rel ← [Relation.eq,.ne,.lt,.le,.gt,.ge].find? fun r => r.name == op
  return ⟨← atom left, rel, ← atom right⟩

private def parse (bytes : ByteArray) : Option Selector := do
  let text ← String.fromUTF8? bytes
  let [_, body] := text.splitOn "-> Position {\n" | none
  let [line, reject, next, terminal, "    } else {", ordinary, "    }", "}", ""] :=
    body.splitOn "\n" | none
  let ["if",a,op,b,"||",c,op',d,"||",i,cmp,n,"{"] :=
    line.trimAscii.toString.splitOn " " | none
  let ["}","else","if",j,cmp',m,"{"] := next.trimAscii.toString.splitOn " " | none
  return ⟨← readTest readKey a op b, ← readTest readKey c op' d,
    ← readTest readIndex i cmp n, ← readResult reject,
    ← readTest readIndex j cmp' m, ← readResult terminal, ← readResult ordinary⟩

def decode (source : ByteArray) : Option Selector := do
  let p ← parse source
  guard (source = p.render)
  return p

def check (source : ByteArray) : Bool := decide (decode source = some required)

-- Unsigned comparisons and copies are the only scalar operations.
-- Their natural number meaning needs no wraparound or pointer premise.
def Relation.eval (x y : Nat) : Relation → Bool
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)

def Test.eval (t : Test α) (read : α → Nat) :=
  t.relation.eval (read t.left) (read t.right)

def Result.eval (read : Index → Nat) : Result → Position
  | .invalid => .invalid
  | .terminator => .terminator
  | .operation i => .operation (read i)

def Selector.eval (p : Selector)
    (activeMachine activeBlock nextOperation machine block operationCount : Nat) : Position :=
  let keys : Key → Nat
    | .activeMachine => activeMachine
    | .activeBlock => activeBlock
    | .machine => machine
    | .block => block
  let indices : Index → Nat
    | .nextOperation => nextOperation
    | .operationCount => operationCount
  let branch := if p.first.eval keys || p.second.eval keys || p.limit.eval indices then p.reject
                else if p.last.eval indices then p.terminal else p.ordinary
  branch.eval indices

-- Pure semantics for the decoded fragment. Evaluating a selector never
-- authorizes an installation or runs a guest.
def run (source : ByteArray)
    (activeMachine activeBlock nextOperation machine block operationCount : Nat) : Option Position :=
  (decode source).map fun p =>
    p.eval activeMachine activeBlock nextOperation machine block operationCount

variable {source : ByteArray}

theorem accepted (ok : check source = true) :
    source = required.render ∧ decode source = some required := by
  have decoded := of_decide_eq_true ok
  refine ⟨?_, decoded⟩
  unfold decode at decoded
  obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨_,same,result⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj result
  simpa [guard, failure] using same

theorem exact (ok : check source = true) :
    ∀ activeMachine activeBlock nextOperation machine block operationCount,
      run source activeMachine activeBlock nextOperation machine block operationCount =
        some (position activeMachine activeBlock nextOperation machine block operationCount) := by
  intro activeMachine activeBlock nextOperation machine block operationCount
  simp [run, (accepted ok).2, required, Selector.eval, Test.eval, Relation.eval, position]
  split <;> first | rfl | split <;> rfl

theorem invalid {a b i m k n : Nat} (bad : a ≠ m ∨ b ≠ k ∨ n < i) :
    position a b i m k n = .invalid := by
  rcases bad with h | h | h <;> simp [position, h]

theorem operation {m k i n : Nat} (lt : i < n) :
    position m k i m k n = .operation i := by
  simp [position, Nat.ne_of_lt lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]

theorem terminator (m k n : Nat) :
    position m k n m k n = .terminator := by
  simp [position]

-- Neither a stale identity nor a cursor beyond the terminator can
-- evaluate to an operation or to a terminator on a checked source.
theorem rejected (ok : check source = true) {a b i m k n : Nat} :
    run source a b i m k n = some .invalid ↔ a ≠ m ∨ b ≠ k ∨ n < i := by
  rw [exact ok]
  constructor
  · intro h
    by_cases machine : a = m
    case neg => exact .inl machine
    subst a
    by_cases block : b = k
    case neg => exact .inr (.inl block)
    subst b
    rcases Nat.lt_trichotomy i n with lt | rfl | gt
    · simp [operation lt] at h
    · simp [terminator] at h
    · exact .inr (.inr gt)
  · intro bad
    rw [invalid bad]

#print axioms invalid
#print axioms operation
#print axioms terminator
#print axioms rejected
#print axioms accepted
#print axioms exact

end Omega.Synchronization.Compiler.RustCursor
