import CompiledHandles

namespace Omega.DriverFlow.Handles.FlatWrites
open Omega.DriverFlow.Compiled (program)
open Handles.Compiled (operands)

variable {C H : Type} [DecidableEq H]

-- Every state of the nested run retains this request in the same physical
-- stack position relative to the caller, including across nested records.
inductive Under (q : Request C H) (caller : List (Slot C H)) (entry : State C H) :
    State C H → List (Write C H) → Prop where
  | start : Outstanding q caller entry → Under q caller entry entry []
  | next : Under q caller entry here hist → Step operands program here last added →
      Outstanding q caller last → Under q caller entry last (added ++ hist)

theorem Under.protected {q : Request C H} (steps : Under q caller entry s hist) : Outstanding q caller s := by
  cases steps <;> assumption

theorem Under.run {q : Request C H} (steps : Under q caller entry s hist) : Run operands program entry s hist := by
  induction steps with
  | start => exact .start
  | next _ step _ ih => exact .next ih step

omit [DecidableEq H] in
private theorem above_caller {q : Request C H} (busy : Outstanding q caller s) : s.stack ≠ caller := by
  rintro same
  obtain ⟨above,stack⟩ := busy
  have len := congrArg List.length (same.symm.trans stack)
  simp at len
  omega

theorem Under.invocation {q : Request C H} (steps : Under q caller entry s hist)
    (miss : Step operands program ⟨.infer q,caller,initial⟩ entry []) :
    Invocation operands program caller q initial s hist := by
  induction steps with
  | start => exact .next .start (by intros; contradiction) miss
  | next inner step _ ih => exact .next ih (fun _ _ => above_caller inner.protected) step

structure Miss (q : Request C H) (caller : List (Slot C H)) (input : Table H) (entry : State C H) where
  rule : Rule
  admitted : rule ∈ program
  source : rule.source = .op "Infer" .inferred
  frames : List Frame
  saved : rule.pushed = remember :: frames
  absent : input q.key = none
  dispatch : entry.point.erase = rule.next
  stack : entry.stack = push frames (.memo q :: caller)
  table : entry.table = input

theorem Miss.step {q : Request C H} (m : Miss q caller input entry) :
    Step operands program ⟨.infer q,caller,input⟩ entry [] := by
  obtain ⟨r,mem,src,fs,pushed,absent,next,stk,tab⟩ := m
  cases entry
  subst_vars
  exact .miss r mem src pushed absent next

-- Histories store the newest write first. Chronologically the outer prefix
-- precedes the miss, the nested writes follow it, and the record is next.
structure Origin (first : State C H) (q : Request C H) (caller : List (Slot C H))
    (last : State C H) (beforeRecord : List (Write C H)) where
  input : Table H
  entry : State C H
  earlier : List (Write C H)
  nested : List (Write C H)
  prefixRun : Run operands program first ⟨.infer q,caller,input⟩ earlier
  miss : Miss q caller input entry
  body : Under q caller entry last nested
  history : beforeRecord = nested ++ earlier

private def Origin.later {q : Request C H} (o : Origin first q caller here hist)
    (step : Step operands program here last added) (busy : Outstanding q caller last) :
    Origin first q caller last (added ++ hist) :=
  ⟨o.input,o.entry,o.earlier,added ++ o.nested,o.prefixRun,o.miss,.next o.body step busy,
    by simpa only [List.append_assoc] using congrArg (added ++ ·) o.history⟩

omit [DecidableEq H] in
private theorem strip_pending (frames : List Frame) {q : Request C H}
    (stack : push frames ss = above ++ .memo q :: caller) :
    ∃ rest, ss = rest ++ .memo q :: caller := by
  unfold push at stack
  generalize frames.reverse = fs at stack
  induction fs generalizing above with
  | nil => exact ⟨above,stack⟩
  | cons f fs ih =>
    cases above with
    | nil => cases stack
    | cons a tail => exact ih (List.cons.inj stack).2

private theorem origin {first last : State C H} (run : Run operands program first last hist)
    (empty : first.stack = []) {q : Request C H} (busy : Outstanding q caller last) :
    Nonempty (Origin first q caller last hist) := by
  induction run with
  | start =>
    obtain ⟨above,stack⟩ := busy
    have len := congrArg List.length (empty.symm.trans stack)
    simp at len
  | @next here hist last added prefixRun step ih =>
    obtain ⟨above,atLast⟩ := busy
    have still : Outstanding q caller last := ⟨above,atLast⟩
    cases step with
    | hit r mem src fs found =>
      obtain ⟨o⟩ := ih ⟨above,atLast⟩
      exact ⟨o.later (.hit r mem src fs found) still⟩
    | fresh r mem src other nxt =>
      obtain ⟨o⟩ := ih (strip_pending _ atLast)
      exact ⟨o.later (.fresh r mem src other nxt) still⟩
    | parent r mem src other ready nxt =>
      obtain ⟨xs,stack⟩ := strip_pending _ atLast
      obtain ⟨o⟩ := ih ⟨_::xs,congrArg (List.cons _) stack⟩
      exact ⟨o.later (.parent r mem src other ready nxt) still⟩
    | record r mem src =>
      obtain ⟨o⟩ := ih ⟨_::above,congrArg (List.cons _) atLast⟩
      exact ⟨o.later (.record r mem src) still⟩
    | miss r mem src saved absent nxt =>
      obtain ⟨xs,stack⟩ := strip_pending _ atLast
      cases xs with
      | nil =>
        obtain ⟨same,tail⟩ := List.cons.inj stack
        cases same
        subst_vars
        exact ⟨⟨_,_,hist,[],prefixRun,⟨r,mem,src,_,saved,absent,nxt,rfl,rfl⟩,.start still,rfl⟩⟩
      | cons x xs =>
        obtain ⟨o⟩ := ih ⟨xs,(List.cons.inj stack).2⟩
        exact ⟨o.later (.miss r mem src saved absent nxt) still⟩

-- A cut identifies one occurrence, even when the same request and value
-- appear more than once. The final suffix may still have outstanding work.
structure Recorded (first last : State C H) (w : Write C H) (newer older : List (Write C H)) where
  caller : List (Slot C H)
  atRecord : Table H
  origin : Origin first w.request caller ⟨.inferred w.child,.memo w.request :: caller,atRecord⟩ older
  record : Step operands program ⟨.inferred w.child,.memo w.request :: caller,atRecord⟩
    ⟨.inferred w.child,caller,put atRecord w.request.key w.child⟩ [w]
  suffixRun : Run operands program ⟨.inferred w.child,caller,put atRecord w.request.key w.child⟩ last newer

theorem Recorded.invocation {w : Write C H} (r : Recorded first last w newer older) :
    Invocation operands program r.caller w.request r.origin.input
      ⟨.inferred w.child,r.caller,put r.atRecord w.request.key w.child⟩ (w :: r.origin.nested) := by
  exact .next (r.origin.body.invocation r.origin.miss.step)
    (fun _ _ => above_caller r.origin.body.protected) r.record

theorem Recorded.tables {w : Write C H} (r : Recorded first last w newer older) :
    (∀ key, r.origin.input key = replay first.table key r.origin.earlier) ∧
    (∀ key, r.atRecord key = replay r.origin.input key r.origin.nested) ∧
    (∀ key, last.table key = replay (put r.atRecord w.request.key w.child) key newer) := by
  refine ⟨Compiled.all_entries r.origin.prefixRun,?_,Compiled.all_entries r.suffixRun⟩
  intro key
  exact (Compiled.all_entries r.origin.body.run key).trans (congrArg (fun tbl => replay tbl key r.origin.nested) r.origin.miss.table)

theorem write_at {first last : State C H} (run : Run operands program first last hist)
    (empty : first.stack = []) (split : hist = newer ++ w :: older) :
    Nonempty (Recorded first last w newer older) := by
  induction run generalizing newer with
  | start =>
    have impossible := congrArg List.length split
    simp at impossible
  | @next here hist last added prefixRun step ih =>
    cases step with
    | record r hr src =>
      cases newer with
      | nil =>
        obtain ⟨same,rest⟩ := List.cons.inj split
        subst_vars
        obtain ⟨o⟩ := origin prefixRun empty ⟨[],rfl⟩
        exact ⟨⟨_,_,o,.record r hr src,.start⟩⟩
      | cons head newer =>
        obtain ⟨same,rest⟩ := List.cons.inj split
        subst head
        obtain ⟨o⟩ := ih rest
        exact ⟨{o with suffixRun := .next o.suffixRun (.record r hr src)}⟩
    | hit r hr src fs found =>
      obtain ⟨o⟩ := ih split
      exact ⟨{o with suffixRun := .next o.suffixRun (.hit r hr src fs found)}⟩
    | miss r hr src saved absent nxt =>
      obtain ⟨o⟩ := ih split
      exact ⟨{o with suffixRun := .next o.suffixRun (.miss r hr src saved absent nxt)}⟩
    | fresh r hr src other nxt =>
      obtain ⟨o⟩ := ih split
      exact ⟨{o with suffixRun := .next o.suffixRun (.fresh r hr src other nxt)}⟩
    | parent r hr src other ready nxt =>
      obtain ⟨o⟩ := ih split
      exact ⟨{o with suffixRun := .next o.suffixRun (.parent r hr src other ready nxt)}⟩

theorem every_write {first last : State C H} (run : Run operands program first last hist)
    (empty : first.stack = []) (member : w ∈ hist) :
    ∃ newer older, hist = newer ++ w :: older ∧ Nonempty (Recorded first last w newer older) := by
  obtain ⟨newer,older,split⟩ := List.append_of_mem member
  exact ⟨newer,older,split,write_at run empty split⟩

-- The compiled lambda rule requests a domain and then a body. When they
-- share an input, the body can hit the domain's write before the parent writes.
theorem shared_child {outer child : Request C H} (m : Table H)
    (outerMiss : m outer.key = none) (childMiss : m child.key = none) (childType parentType : H) :
    let updated := put m child.key childType
    let first : State C H := ⟨.infer outer,[],m⟩
    let last : State C H := ⟨.inferred parentType,[],put updated outer.key parentType⟩
    let wc : Write C H := ⟨child,childType⟩
    let wp : Write C H := ⟨outer,parentType⟩
    Run operands program first last [wp,wc] ∧
    Nonempty (Recorded first last wc [wp] []) ∧ Nonempty (Recorded first last wp [] [wc]) := by
  intro updated first last wc wp
  let domain : Frame := ⟨"LambdaDomain",some .inferred,.inferred⟩
  let body : Frame := ⟨"LambdaBody",some .inferred,.inferred⟩
  let openRule : Rule := ⟨.op "Infer" .inferred,[remember,domain],.run "Infer" .inferred⟩
  let scalar : Rule := ⟨.op "Infer" .inferred,[remember],.delivered .inferred⟩
  let memo : Rule := ⟨.frame remember,[],.delivered .inferred⟩
  let second : Rule := ⟨.frame domain,[body],.run "Infer" .inferred⟩
  let hit : Rule := ⟨.op "Infer" .inferred,[],.delivered .inferred⟩
  let ret : Rule := ⟨.frame body,[],.delivered .inferred⟩
  have active : Run operands program first ⟨.infer child,[.pending domain,.memo outer],m⟩ [] :=
    .next .start (.miss openRule (by decide) rfl (fs:=[domain]) rfl outerMiss rfl)
  have leaf : Run operands program first ⟨.inferred childType,[.memo child,.pending domain,.memo outer],m⟩ [] :=
    .next active (.miss scalar (by decide) rfl (fs:=[]) rfl childMiss rfl)
  have saved := Run.next leaf (.record memo (by decide) rfl)
  have repeatChild : Run operands program first ⟨.infer child,[.pending body,.memo outer],updated⟩ [wc] :=
    .next saved (.parent second (by decide) rfl (by decide) rfl rfl)
  have cached := Run.next repeatChild (.hit hit (by decide) rfl rfl (h:=childType) (by simp [updated,put]))
  have made : Run operands program first ⟨.inferred parentType,[.memo outer],updated⟩ [wc] :=
    .next cached (.parent ret (by decide) rfl (by decide) rfl rfl)
  have done : Run operands program first last [wp,wc] := .next made (.record memo (by decide) rfl)
  exact ⟨done,write_at done rfl rfl,write_at done rfl rfl⟩

-- An incoming memo frame could belong to an earlier invocation outside the
-- supplied run. With an already populated key, its record has no local miss.
theorem incoming_frame {q : Request C H} (m : Table H) (h old : H) (found : m q.key = some old) :
    let first : State C H := ⟨.inferred h,[.memo q],m⟩
    let last : State C H := ⟨.inferred h,[],put m q.key h⟩
    let w : Write C H := ⟨q,h⟩
    Run operands program first last [w] ∧ ¬ Nonempty (Recorded first last w [] []) := by
  intro first last w
  constructor
  · exact .next .start (.record ⟨.frame remember,[],.delivered .inferred⟩ (by decide) rfl)
  · rintro ⟨r⟩
    have split := r.origin.history.symm
    have earlier := (List.append_eq_nil_iff.mp split).2
    have value := r.tables.1 q.key
    rw [earlier] at value
    have impossible := r.origin.miss.absent.symm.trans (value.trans found)
    cases impossible

#print axioms write_at
#print axioms every_write
#print axioms Recorded.invocation
#print axioms Recorded.tables
#print axioms shared_child
#print axioms incoming_frame
end Omega.DriverFlow.Handles.FlatWrites