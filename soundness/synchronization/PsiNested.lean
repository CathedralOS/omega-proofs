import PsiImage

namespace Omega.Synchronization.Psi.Nested

-- Prefix trees have no implicit jumps. A branch owns its entire suffix.
inductive Code where
  | ret
  | acquire (x : Nat) (k : Code)
  | release (x : Nat) (k : Code)
  | publish (x : Nat) (k : Code)
  | wait (x : Nat) (k : Code)
  | callback (id : Nat) (body resume : Code)
  | irq (x : Nat) (handler resume : Code)
  | attempt (x : Nat) (yes no : Code)
  deriving Repr, DecidableEq

inductive Kind where
  | callback (id : Nat)
  | irq (x : Nat)
  deriving Repr

structure Frame where
  kind : Kind
  held : List Nat
  resume : Code
  deriving Repr

structure Thread where
  held : List Nat
  sent : List Nat
  code : Code
  stack : List Frame
  deriving Repr

abbrev Program (n : Nat) := Fin n → Code
abbrev State (n : Nat) := Fin n → Thread

def suspended (stack : List Frame) := stack.flatMap Frame.held
def owned (t : Thread) := t.held ++ suspended t.stack

variable {n : Nat}

def initial (p : Program n) : State n := fun i => ⟨[], [], p i, []⟩
def free (s : State n) (x : Nat) : Bool :=
  (List.finRange n).all fun i => !(owned (s i)).contains x
def ready (s : State n) (x : Nat) : Bool :=
  (List.finRange n).any fun i => (s i).sent.contains x

def enter (t : Thread) (kind : Kind) (body resume : Code) : Thread :=
  ⟨[], t.sent, body, ⟨kind, t.held, resume⟩ :: t.stack⟩

def step (t : Thread) (available signalled : Nat → Bool) (deliver : Bool) : Option Thread :=
  match t.code with
  | .ret =>
    match t.stack with
    | [] => none
    | f :: fs =>
      if t.held.isEmpty then some ⟨f.held, t.sent, f.resume, fs⟩ else none
  | .acquire x k =>
    if available x then some { t with held := x :: t.held, code := k } else none
  | .release x k =>
    if t.held.contains x then some { t with held := t.held.erase x, code := k } else none
  | .publish x k => some { t with sent := x :: t.sent, code := k }
  | .wait x k => if signalled x then some { t with code := k } else none
  | .callback id body k => some (enter t (.callback id) body k)
  | .irq x body k =>
    if deliver then some (enter t (.irq x) body k) else some { t with code := k }
  | .attempt x yes no =>
    if available x then some { t with held := x :: t.held, code := yes }
    else some { t with code := no }

def next? (s : State n) (i : Fin n) (deliver : Bool) :=
  step (s i) (free s) (ready s) deliver

def update (s : State n) (i : Fin n) (t : Thread) : State n :=
  fun j => if j = i then t else s j

def finished (t : Thread) : Bool :=
  match t.code with
  | .ret => t.held.isEmpty && t.stack.isEmpty
  | _ => false

inductive Reaches (p : Program n) : State n → Prop where
  | start : Reaches p (initial p)
  | step {s : State n} {i : Fin n} {t : Thread} {deliver : Bool} (before : Reaches p s)
      (run : next? s i deliver = some t) : Reaches p (update s i t)

end Omega.Synchronization.Psi.Nested
