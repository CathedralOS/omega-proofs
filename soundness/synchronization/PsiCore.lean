import Workers

namespace Omega.Synchronization.Psi

-- The executable instruction set after checked decoding. Unit return
-- terminates a worker and is represented by an empty instruction stream.
inductive Op where
  | acquire (lock : Nat)
  | release (lock : Nat)
  | publish (signal : Nat)
  | wait (signal : Nat)
  deriving DecidableEq, Repr

abbrev Program (n : Nat) := Fin n → List Op

structure Thread where
  held : List Nat
  sent : List Nat
  code : List Op
  deriving Repr

abbrev State (n : Nat) := Fin n → Thread

variable {n : Nat}

def initial (p : Program n) : State n := fun i => ⟨[], [], p i⟩

def free (s : State n) (x : Nat) : Bool :=
  (List.finRange n).all fun i => !(s i).held.contains x

def ready (s : State n) (x : Nat) : Bool :=
  (List.finRange n).any fun i => (s i).sent.contains x

def next? (s : State n) (i : Fin n) : Option Thread :=
  let t := s i
  match t.code with
  | [] => none
  | .acquire x :: rest =>
    if free s x then some ⟨x :: t.held, t.sent, rest⟩ else none
  | .release x :: rest =>
    if t.held.contains x then some ⟨t.held.erase x, t.sent, rest⟩ else none
  | .publish x :: rest => some ⟨t.held, x :: t.sent, rest⟩
  | .wait x :: rest =>
    if ready s x then some ⟨t.held, t.sent, rest⟩ else none

def update (s : State n) (i : Fin n) (t : Thread) : State n :=
  fun j => if j = i then t else s j

inductive Reaches (p : Program n) : State n → Prop where
  | start : Reaches p (initial p)
  | step {s : State n} {i : Fin n} {t : Thread} (before : Reaches p s)
      (run : next? s i = some t) : Reaches p (update s i t)

def finished (t : Thread) : Bool := t.code.isEmpty && t.held.isEmpty

def Blocked (s : State n) (g : Fin n → Prop) (i : Fin n) : Prop :=
  finished (s i) = false ∧ next? s i = none ∧
    match (s i).code with
    | .acquire x :: _ => ∃ j, g j ∧ x ∈ (s j).held
    | _ => True

def InternalDeadlock (s : State n) : Prop :=
  ∃ g : Fin n → Prop, (∃ i, g i) ∧ ∀ i, g i → Blocked s g i

def extract : List Op → Workers.Code
  | [] => .done
  | .acquire x :: xs => .acquire x (extract xs)
  | .release x :: xs => .release x (extract xs)
  | .publish x :: xs => .publish x (extract xs)
  | .wait x :: xs => .wait x (extract xs)

def canonical (p : Program n) : Fin n → Workers.Code := fun i => extract (p i)

end Omega.Synchronization.Psi
