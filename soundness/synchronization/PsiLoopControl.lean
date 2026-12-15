import PsiControl
import PsiLoopSource

namespace Omega.Synchronization.Compiler.LoopControl
open Cursor LoopSource

-- A point pairs an actual instruction with the remaining source control.
-- The scalar routine and the saved return after a tail call each have
-- their own continuation. Neither permits another call or a branch.
inductive Pending where
  | body (flow : Flow)
  | scalar
  | unwind
  deriving DecidableEq, Repr

structure Point where
  pc : PC
  pending : Pending
  deriving DecidableEq, Repr

structure Program where
  states : List LoopSource.State
  names : List (Nat × String)
  code : Code

def definitions (p : Program) : List (String × Nat × Flow) :=
  (p.states.zipIdx 1).map fun (s,id) => (s.name,id,s.flow)

def operator (p : Program) (name : String) (id : Nat) : Prop :=
  p.states.length < id ∧ p.names.filter (fun row => row.2 == name) = [(id,name)]

instance (p name id) : Decidable (operator p name id) := by unfold operator; infer_instance

-- The rules below give names and branch arms their source meaning.
-- A transfer to another state can remain a tail call, or the optimizer
-- may inline its body, including a jump back to a previous loop header.
inductive Matches (p : Program) (pc : PC) : Pending → Action → List Point → Prop where
  | localStep g : Matches p pc g .localOp [⟨pc.next,g⟩]
  | jump g edge b : Matches p pc g (.jump edge b) [⟨pc.atBlock b,g⟩]
  | branch left right a b c d : Matches p pc (.body (.branch left right)) (.branch a b c d)
      [⟨pc.atBlock b,.body left⟩, ⟨pc.atBlock d,.body right⟩]
  | tail {name id f} (target : (definitions p).lookup name = some (id,f)) :
      Matches p pc (.body (.goto name)) (.call id)
        [⟨enter p.code id,.body f⟩, ⟨pc.next,.unwind⟩]
  | inlineState {name id f a next} (target : (definitions p).lookup name = some (id,f))
      (body : Matches p pc (.body f) a next) : Matches p pc (.body (.goto name)) a next
  | numeric {name id} (f : Flow) (target : operator p name id) :
      Matches p pc (.body (.op name f)) (.call id)
        [⟨enter p.code id,.scalar⟩, ⟨pc.next,.body f⟩]
  | finish : Matches p pc (.body .done) .retUnit []
  | result : Matches p pc .scalar .ret []
  | unwind : Matches p pc .unwind .retUnit []

private def consume (p : Program) (pc : PC) : Pending → Action → Option (List Point)
  | g, .localOp => some [⟨pc.next,g⟩]
  | g, .jump _ b => some [⟨pc.atBlock b,g⟩]
  | .body (.branch left right), .branch _ b _ d =>
    some [⟨pc.atBlock b,.body left⟩, ⟨pc.atBlock d,.body right⟩]
  | .body (.op name f), .call id =>
    if operator p name id then some [⟨enter p.code id,.scalar⟩, ⟨pc.next,.body f⟩] else none
  | .body .done, .retUnit | .scalar, .ret | .unwind, .retUnit => some []
  | _, _ => none

variable {p : Program} {pc : PC} {a : Action} {g : Pending} {next : List Point}

private theorem consumed (ok : consume p pc g a = some next) : Matches p pc g a next := by
  unfold consume at ok
  split at ok <;> try contradiction
  · cases ok; exact .localStep _
  · cases ok; exact .jump _ _ _
  · cases ok; exact .branch _ _ _ _ _ _
  · split at ok
    next valid => cases ok; exact .numeric _ valid
    · contradiction
  · cases ok; exact .finish
  · cases ok; exact .result
  · cases ok; exact .unwind

-- Fuel limits the search for a finite inlining witness at one PC.
-- Running out is a refusal. There is no fuel argument to execution.
def advance (p : Program) (pc : PC) (a : Action) : Nat → Pending → Option (List Point)
  | 0, _ => none
  | n+1, g =>
    match consume p pc g a with
    | some xs => some xs
    | none =>
      match g with
      | .body (.goto name) => do
        let (id,body) ← (definitions p).lookup name
        if a = .call id then return [⟨enter p.code id,.body body⟩, ⟨pc.next,.unwind⟩]
        advance p pc a n (.body body)
      | _ => none

theorem advance_sound {n} (ok : advance p pc a n g = some next) :
    Matches p pc g a next := by
  induction n generalizing g with
  | zero => contradiction
  | succ n ih =>
    simp only [advance] at ok
    split at ok
    next direct => cases ok; exact consumed direct
    · split at ok
      · obtain ⟨⟨id,f⟩,target,rest⟩ := Option.bind_eq_some_iff.mp ok
        dsimp only at rest
        split at rest
        next same => subst a; cases rest; exact .tail target
        · exact .inlineState target (ih rest)
      · contradiction

-- Require a finite route from every related PC to a call, branch or
-- return. A cycle of compiler-introduced jumps cannot hide a source edge.
inductive Exposes (code : Code) : PC → Prop where
  | event {pc : PC} {a : Action} (read : fetch code pc = some a)
      (event : (∃ id, a = .call id) ∨ (∃ i b j d, a = .branch i b j d) ∨
        a = .ret ∨ a = .retUnit) : Exposes code pc
  | jump {pc : PC} {e b : Nat} (read : fetch code pc = some (.jump e b))
      (tail : Exposes code (pc.atBlock b)) : Exposes code pc
  | localStep {pc : PC} (read : fetch code pc = some .localOp)
      (tail : Exposes code pc.next) : Exposes code pc

def exposes (code : Code) : Nat → PC → Bool
  | 0, _ => false
  | n+1, pc =>
    match fetch code pc with
    | some .localOp => exposes code n pc.next
    | some (.jump _ b) => exposes code n (pc.atBlock b)
    | some (.call _) | some (.branch ..) | some .ret | some .retUnit => true
    | _ => false

theorem exposes_sound {code n} (ok : exposes code n pc = true) :
    Exposes code pc := by
  induction n generalizing pc with
  | zero => contradiction
  | succ _ ih =>
    rw [exposes] at ok
    split at ok
    next h => exact .localStep h (ih ok)
    next h => exact .jump h (ih ok)
    next h => exact .event h (.inl ⟨_,rfl⟩)
    next h => exact .event h (.inr (.inl ⟨_,_,_,_,rfl⟩))
    next h => exact .event h (.inr (.inr (.inl rfl)))
    next h => exact .event h (.inr (.inr (.inr rfl)))
    · contradiction

def starts (p : Program) : List Point :=
  (definitions p).map fun (_,id,f) => ⟨enter p.code id,.body f⟩

private def successors (p : Program) (pt : Point) : Option (List Point) := do
  let a ← fetch p.code pt.pc
  advance p pt.pc a (p.states.length + 1) pt.pending

-- The search only proposes a finite relation. Validate its roots and
-- every edge separately, including both arms of a branch and returns.
private def explore (p : Program) : Nat → List Point → List Point → List Point
  | 0, _, seen | _, [], seen => seen
  | n+1, current :: todo, seen =>
    if current ∈ seen then explore p n todo seen
    else explore p n ((successors p current).getD [] ++ todo) (current :: seen)

def size (code : Code) := (code.flatMap fun m => m.blocks.flatMap Block.ops).length

def propose (p : Program) : List Point :=
  explore p (3 * size p.code + p.states.length) (starts p) []

def verify (p : Program) (relation : List Point) : Bool :=
  (starts p).all (fun pt => decide (pt ∈ relation)) &&
  relation.all fun pt =>
    exposes p.code (size p.code) pt.pc &&
    match successors p pt with
    | none => false
    | some next => next.all fun v => decide (v ∈ relation)

def Closed (p : Program) (relation : List Point) : Prop :=
  (∀ pt ∈ starts p, pt ∈ relation) ∧
    ∀ pt ∈ relation, Exposes p.code pt.pc ∧
      ∃ a next, fetch p.code pt.pc = some a ∧ Matches p pt.pc pt.pending a next ∧
        ∀ v ∈ next, v ∈ relation

variable {relation : List Point}

theorem verified (ok : verify p relation = true) : Closed p relation := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1, ?_⟩
  intro pt mem
  obtain ⟨finite, step⟩ := ok.2 pt mem
  refine ⟨exposes_sound finite, ?_⟩
  split at step
  · contradiction
  next found =>
    obtain ⟨a, read, matched⟩ := Option.bind_eq_some_iff.mp found
    exact ⟨a, _, read, advance_sound matched, by simpa only [List.all_eq_true, decide_eq_true_eq] using step⟩

def Inside (relation : List Point) (pc : PC) : Prop :=
  ∃ g, Point.mk pc g ∈ relation

def Tracks (relation : List Point) (s : Config) : Prop :=
  Inside relation s.pc ∧ ∀ pc ∈ s.saved, Inside relation pc

private theorem pop {s : Config} (tracks : Tracks relation s) :
    Tracks relation (leave s) := by
  unfold leave
  split
  · exact tracks
  next pc rest eq =>
    have saved := tracks.2
    rw [eq, List.forall_mem_cons] at saved
    exact saved

private theorem move {s : Config} {u : Choice} (tracks : Tracks relation s)
    (matchesSource : Matches p s.pc g a next)
    (closed : ∀ v ∈ next, v ∈ relation) : Tracks relation (dispatch p.code u s a) := by
  induction matchesSource with
  | localStep | jump =>
    simp only [List.forall_mem_cons] at closed
    exact ⟨⟨_,closed.1⟩, tracks.2⟩
  | branch =>
    simp only [List.forall_mem_cons] at closed
    simp only [dispatch]
    split
    · exact ⟨⟨_,closed.1⟩, tracks.2⟩
    · exact ⟨⟨_,closed.2.1⟩, tracks.2⟩
  | tail | numeric =>
    simp only [List.forall_mem_cons] at closed
    exact ⟨⟨_,closed.1⟩, List.forall_mem_cons.mpr ⟨⟨_,closed.2.1⟩, tracks.2⟩⟩
  | inlineState _ _ ih => exact ih closed
  | finish | result | unwind => exact pop tracks

theorem preserved {s : Config} (closed : Closed p relation)
    (tracks : Tracks relation s) (u : Choice) : Tracks relation (step p.code u s) := by
  obtain ⟨g, mem⟩ := tracks.1
  obtain ⟨_, a, next, read, matchesSource, destinations⟩ := closed.2 ⟨_,g⟩ mem
  unfold step
  simp only [read]
  split
  · exact tracks
  split <;> try exact tracks
  · split
    · exact tracks
    · split
      · exact tracks
      · exact move tracks matchesSource destinations
  · split <;> exact tracks
  · split <;> exact tracks

variable {q : Hosted.Request} {bs : List Serial.Body} {offers : Hosted.Link.Offers}
  {catalog : List Nat} {table : Hosted.Link.Bindings} {capture : Option Hosted.Installation}
  {live : Nat → Bool} {c : Mandatory.CertifiedPsi q bs offers catalog table capture live}
  {env : Serial.Environment} {s : Config}

-- Every reachable frame has a source explanation, even if it is suspended
-- at a recursive call. The search budget cannot restrict this induction.
theorem invariant (closed : Closed p relation)
    (root : Inside relation (enter p.code c.val.entry)) (path : Reach c env p.code s) :
    ∀ pc ∈ s.pc :: s.saved, Exposes p.code pc ∧
      ∃ g a next, Point.mk pc g ∈ relation ∧ fetch p.code pc = some a ∧
        Matches p pc g a next ∧ ∀ v ∈ next, v ∈ relation := by
  have t : Tracks relation s := by
    induction path with
    | start _ => exact ⟨root, by simp [initial]⟩
    | next _ _ ih => exact preserved closed ih _
  intro pc frame
  obtain ⟨g,mem⟩ := (List.forall_mem_cons.mpr t) pc frame
  obtain ⟨finite,a,next,read,matched,rest⟩ := closed.2 ⟨pc,g⟩ mem
  exact ⟨finite,g,a,next,mem,read,matched,rest⟩

#print axioms advance_sound
#print axioms exposes_sound
#print axioms verified
#print axioms preserved
#print axioms invariant

end Omega.Synchronization.Compiler.LoopControl
