import PsiCliSelection
import PsiCliDispatch

namespace Omega.Synchronization.Compiler.CliClosure
open ExitWire ServiceWire Hosted Hosted.Link Serial

-- Linux service surfaces in this authenticated layout. Surface identities
-- are one-based local indexes. Choices and candidates index module names.
private def string : Read String := do
  let n ← word32
  need (n ≤ 1048576) "service text too long"
  let c ← get
  skip n
  let some s := String.fromUTF8? (c.bytes.extract c.pos (c.pos+n)) | throw "service text"
  return s

private def packageId : Read (Option String) := do
  if !(← flag) then return none
  let c ← get
  digest
  return some (keyHex (c.bytes.extract c.pos (c.pos+32)))

private def name (ids : Array String) : Read String := do
  let i ← word32
  need (i != 0) "null service identity"
  let some value := ids[i-1]? | throw "unknown service identity"
  return value

private def membership : Read Unit := do
  match ← byte with
  | 1 => pure ()
  | 2 | 3 => discard word32
  | _ => throw "unknown method membership"
  table do
    match ← byte with
    | 1 | 2 => discard string
    | 3 => discard word64
    | _ => throw "unknown membership projection"
  discard string

private def method (ids : Array String) : Read String := do
  discard flag
  discard string; discard string; discard packageId
  let requirement ← name ids
  let n ← word32
  need ((← count) == n) "method arity"
  for _ in [:n] do discard (name ids)
  digest
  emptyLists 1
  if ← flag then discard (name ids) else need ((← word32) == 0) "unexpected result"
  emptyLists 1
  table membership
  table (discard string)
  emptyLists 1 -- no synchronous invocations
  tag 0 -- no suspension
  discard flag
  discard word64; discard flag
  emptyLists 1 -- no termination premises
  return requirement

structure Surface where
  schema : String
  application : String
  methods : List String

private def surface (spans : Identities) : Read Surface := do
  let schema ← SiteWire.providerName spans
  let application ← SiteWire.providerName spans
  let traitId ← word32
  let mut ids := #[]
  for _ in [:(← count)] do ids := ids.push (← string)
  need (0 < traitId && traitId ≤ ids.size && ids.toList.Nodup) "bad surface names"
  let owner ← packageId
  need ((← count) == 1) "expected one receiver"
  need ((← name ids) == application && (← word32) == traitId && (← packageId) == owner)
    "receiver belongs to another service"
  emptyLists 2 -- no type or lifetime arguments
  let mut requirements := []
  for _ in [:(← count)] do requirements := (← name ids) :: requirements
  let mut methods := []
  for _ in [:(← count)] do methods := (← method ids) :: methods
  need (methods.Nodup && !methods.isEmpty && methods.mergeSort == requirements.mergeSort)
    "service and receiver methods differ"
  return ⟨schema,application,methods.reverse⟩

def read (pub : ByteArray) : Except String (List Surface) := do
  let some spans := CliProduct.names? .hosted pub | throw "bad CLI header"
  let reader : Read (List Surface) := do
    let mut result := []
    for _ in [:11] do result := (← surface spans) :: result
    need ((← get).pos == 37871284) "wrong end of Linux schemas"
    return result.reverse
  reader.run' ⟨pub,37789302,37871284,spans.size⟩

abbrev Roster := List (Nat × Nat)
abbrev Groups := List Roster

-- Match the exact provider and declaration, then the source requirement.
-- Each method has a single closed application on this product. Reject
-- unmatched, repeated, independently composed or unaccounted methods.
def group (choice : ServiceWire.Selection) (schema : Surface) (cs : List Candidate) : Option Roster := do
  guard (choice.schema == schema.schema && choice.application == schema.application)
  let chosen := cs.filter (fun c => c.provider == choice.provider && c.declaration == choice.declaration)
  guard (chosen.length == schema.methods.length)
  schema.methods.mapM fun methodId => do
    let [c] := chosen.filter (·.sourceRequirement == methodId) | none
    guard (CliSelection.belongs choice c && !c.sourceCallable.isEmpty && c.machine != 0)
    return (c.boundary,c.machine)

def groups (pub : ByteArray) (p : CliCode.Program) : Option Groups := do
  let ss := CliSelection.linux (← CliSelection.read pub)
  let schemas ← (read pub).toOption
  guard (ss.length == schemas.length)
  let result ← (ss.zip schemas).mapM fun (s,d) => group s d p.candidates
  let ids := result.flatten.map Prod.fst
  guard ids.Nodup
  return result

def keys (p : CliCode.Program) : List Nat :=
  ((sites (p.code.map Control.inventory)).eraseDups).mergeSort

def reached (p : CliCode.Program) (installed : Roster) : List Nat :=
  let edges := (keys p).filterMap fun k =>
    (installed.lookup (k/2)).map fun m => (k,if k%2 == 0 then 2 else 3,m)
  let bs := p.code.map Control.inventory
  let live := CliDispatch.active (bs.map (bind edges))
  sites (bs.filter (fun b => live.contains b.id))

-- The Rust loop starts with no provider edges. A single invoked method
-- demands its whole fused service. Selections can make additional bodies
-- reachable. Never walk an unused body just because it is a candidate.
def advance (p : CliCode.Program) (gs : Groups) (prior : Roster) : Roster :=
  let demand := (reached p prior).map (· / 2)
  let selected := gs.filter fun methods => methods.any fun row => demand.contains row.1
  selected.flatten.mergeSort (fun a b => a.1 ≤ b.1)

def close (step : Roster → Roster) : Nat → Roster → Option Roster
  | 0,_ => none
  | n+1,x =>
    let next := step x
    if next = x then some x else close step n next

def resolve (pub : ByteArray) (p : CliCode.Program) : Option Roster := do
  let gs ← groups pub p
  close (advance p gs) (gs.length+1) []

-- Actual selection need not carry the checker's fuel bound. Any number
-- of Rust iterations which returns a fixed point yields the same roster.
inductive Settles (step : Roster → Roster) : Roster → Roster → Prop where
  | done {x} : step x = x → Settles step x x
  | next {x y} : step x ≠ x → Settles step (step x) y → Settles step x y

variable {step : Roster → Roster} {n : Nat} {x y z : Roster}

theorem settled (ok : close step n x = some y) : Settles step x y := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    simp only [close] at ok
    split at ok
    · cases Option.some.inj ok
      exact .done (by assumption)
    · exact .next (by assumption) (ih ok)

theorem unique (a : Settles step x y) (b : Settles step x z) : y = z := by
  induction a generalizing z with
  | done same =>
    cases b with
    | done => rfl
    | next different _ => contradiction
  | next different _ ih =>
    cases b with
    | done same => contradiction
    | next _ rest => exact ih rest

#print axioms settled
#print axioms unique
end Omega.Synchronization.Compiler.CliClosure
