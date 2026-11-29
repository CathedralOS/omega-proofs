import CallTrace
import ObservedHandleStep
import ObservedScopeStep

namespace Omega.DriverFlow.RecordedScheduler
open Handles RootCheck

inductive Action (H : Type)
  | check (w goal : H)
  | formed (w goal : H) (sort : String)
  | infer (term : H) (closed : Bool) (scope : Nat)
  | convert (left right carrier : H)
  | checkConversion (left right carrier : H)
  | inferred (h : H)
  | checked
  | converted (yes : Bool)
  deriving DecidableEq

structure Frame (H : Type) where
  name : String
  «prefix» : Option Nat
  args : List String
  memo : Option (Nat × H)
  deriving DecidableEq

structure Sample (H : Type) where
  action : Action H
  frames : List (Frame H)
  bindings : List H

def Sample.handle (s : Sample H) (host : Host H C H) : ObservedHandleStep.Snapshot C H :=
  let point := match s.action with
    | .check .. => .run "Check" .checked
    | .formed .. => .run "CheckFormed" .checked
    | .infer h closed scope => .infer ⟨host.context s.bindings,h,closed,scope⟩
    | .convert .. => .run "Convert" .converted
    | .checkConversion .. => .run "CheckConversion" .converted
    | .inferred k => .inferred k
    | .checked => .checked
    | .converted yes => .converted yes
  ⟨point,s.frames.map Frame.name⟩

def Sample.scope (s : Sample H) : DriverScope.ObservedScopeStep.Snapshot H :=
  ⟨s.bindings,s.frames.map fun f => ⟨f.name,f.prefix⟩⟩

inductive Outcome (H : Type)
  | checked
  | mismatch (expected actual : H)
  deriving DecidableEq

structure Trace (H : Type) where
  first : Sample H
  steps : List (List Nat × Sample H)
  outcome : Outcome H

def Trace.samples (t : Trace H) := t.first :: t.steps.map Prod.snd

structure Rules where
  routes : List (DriverFlow.Rule × DriverScope.Rule)
  frameMode : String → Option DriverScope.Mode
  compiled : ∀ p ∈ routes, p.1 ∈ DriverFlow.Compiled.program ∧ p.2 ∈ DriverScope.Compiled.program

structure Cursor (C H : Type) where
  stack : List (Handles.Slot C H)
  scopes : List (DriverScope.Slot H)
  table : Table H

def Cursor.initial : Cursor C H := ⟨[],[],fun _ => none⟩

def Cursor.atSample (cur : Cursor C H) (host : Host H C H) (s : Sample H) : Handles.State C H :=
  ⟨(s.handle host).point,cur.stack,cur.table⟩

-- A suspended Rust frame keeps its payload across every child tick. The
-- saved inference scope and subject must match the actual pending cache key.
private def framesMatch [DecidableEq H] : List (Frame H) → List (Handles.Slot C H) → Bool
  | [],[] => true
  | f::fs,.memo q::stack => f.memo == some q.key && framesMatch fs stack
  | f::fs,.pending _::stack => f.memo.isNone && framesMatch fs stack
  | _,_ => false

private def queryMatches [DecidableEq H] (host : Host H C H) (s : Sample H) : Bool :=
  match s.action with
  | .infer h closed scope => host.cacheKey s.bindings h == (closed,scope)
  | _ => true

private def operandsMatch [DecidableEq H] (before after : Sample H) : Bool :=
  match before.action,after.action,before.frames.head?.map (·.name) with
  | .converted b,.converted c,some "ConversionScope" => b == c
  | .converted b,_,some "Compared.Annotation" | .converted b,_,some "Compared.Check" => b
  | .check _ expected,.infer h ..,_ => expected == h
  | .convert _ _ c,.infer h ..,_ | .checkConversion _ _ c,.infer h ..,_ => c == h
  | _,_,_ => true

private def keepFrames [DecidableEq H] (rule : DriverFlow.Rule) (before after : Sample H) : Bool :=
  let rest := match rule.source with | .op .. => before.frames | .frame _ => before.frames.drop 1
  after.frames.drop rule.pushed.length == rest

inductive Ticks [DecidableEq H] (host : Host H C H) :
    List H × List (DriverScope.Slot H) → Handles.State C H →
    List H × List (DriverScope.Slot H) → Handles.State C H →
    List (Write C H) → List (CallTrace.Event H C H) → Prop where
  | stop : Ticks host a s a s [] []
  | next : Handles.Step Handles.Compiled.operands DriverFlow.Compiled.program s t added →
      DriverScope.Step DriverScope.Compiled.program a b →
      Ticks host b t z last ws es →
      Ticks host a s z last (ws ++ added) (CallTrace.event a.1 s ++ es)

structure Result (C H : Type) where
  last : Sample H
  cursor : Cursor C H
  writes : List (Write C H)
  events : List (CallTrace.Event H C H)

private def step [DecidableEq H] (rules : Rules) (host : Host H C H) (cur : Cursor C H)
    (before after : Sample H) (i : Nat) :
    Option {ans : Cursor C H × List (Write C H) //
      Handles.Step Handles.Compiled.operands DriverFlow.Compiled.program (cur.atSample host before)
        (ans.1.atSample host after) ans.2 ∧ DriverScope.Step DriverScope.Compiled.program
        (before.bindings,cur.scopes) (after.bindings,ans.1.scopes)} := do
  if h : i < rules.routes.length then
    let pair := rules.routes[i]
    guard (keepFrames pair.1 before after && operandsMatch before after && queryMatches host before &&
      queryMatches host after && framesMatch before.frames cur.stack)
    match one : ObservedHandleStep.single Handles.Compiled.operands pair.1 (before.handle host) (after.handle host)
        cur.stack cur.table with
    | none => none
    | some u =>
      guard (framesMatch after.frames u.stack)
      match two : DriverScope.ObservedScopeStep.advanceRule rules.frameMode pair.1 pair.2
          before.scope after.scope cur.scopes with
      | none => none
      | some next =>
        have mem := rules.compiled pair (List.getElem_mem h)
        return ⟨(⟨u.stack,next,u.table⟩,u.writes),ObservedHandleStep.single_sound mem.1 one,
          DriverScope.ObservedScopeStep.advanceRule_sound mem.2 two⟩
  else none

-- Each transition uses the handle and binding projections of one MIR path.
-- The initial table and every cache write come from the preceding transition.
private def walk [DecidableEq H] (rules : Rules) (host : Host H C H) (cur : Cursor C H)
    (s : Sample H) (rest : List (List Nat × Sample H)) :
    Option {r : Result C H // Ticks host (s.bindings,cur.scopes) (cur.atSample host s)
      (r.last.bindings,r.cursor.scopes) (r.cursor.atSample host r.last) r.writes r.events} :=
  match rest with
  | [] => some ⟨⟨s,cur,[],[]⟩,.stop⟩
  | (candidates,t)::more => do
    let ⟨(next,added),control,scope⟩ ← candidates.findSome? (step rules host cur s t)
    let ⟨later,replayed⟩ ← walk rules host next t more
    return ⟨⟨later.last,later.cursor,later.writes ++ added,CallTrace.event s.bindings (cur.atSample host s) ++ later.events⟩,
      .next control scope replayed⟩

def replay [DecidableEq H] (rules : Rules) (host : Host H C H) (trace : Trace H) :=
  (walk rules host Cursor.initial trace.first trace.steps).map Subtype.val

private theorem replay_ticks [DecidableEq H] {rules : Rules} {host : Host H C H}
    {t : Trace H} {r : Result C H} (ran : replay rules host t = some r) :
    Ticks host (t.first.bindings,[]) (Cursor.initial.atSample host t.first)
      (r.last.bindings,r.cursor.scopes) (r.cursor.atSample host r.last) r.writes r.events := by
  obtain ⟨⟨_,proof⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ran
  exact proof

private theorem Ticks.deliver [DecidableEq H] {host : Host H C H} {op : Call H}
    {cont : op.Value → Script H} (ticks : Ticks host a s b t ws es)
    (last : CallTrace.Execution host (.busy op cont b t) table tail log) :
    CallTrace.Execution host (.busy op cont a s) table (tail ++ ws) (es ++ log) := by
  induction ticks with
  | stop => simpa using last
  | @next _ _ _ _ added _ _ ws es control scope _ ih =>
    simpa [List.append_assoc] using LoggedExec.tick control scope (ih last)

def accepts [DecidableEq H] (rules : Rules) (host : Host H C H) (w goal : H)
    (trace : Trace H) : Option (Result C H) :=
  if trace.first.action = .check w goal ∧ trace.first.bindings = [] ∧
      trace.first.frames = [] ∧ trace.outcome = .checked then
    (replay rules host trace).bind fun r =>
      if r.last.action = .checked ∧ r.last.bindings = [] ∧ r.last.frames = [] ∧
          r.cursor.stack.isEmpty ∧ r.cursor.scopes.isEmpty then some r else none
  else none

theorem accepts_sound [DecidableEq H] {rules : Rules} {host : Host H C H} {w goal : H}
    {trace : Trace H} {r : Result C H} (ok : accepts rules host w goal trace = some r) :
    CallTrace.Execution host (.ready (publicCheck w goal) [] (fun _ => none)) r.cursor.table r.writes r.events := by
  unfold accepts at ok
  split at ok <;> try contradiction
  rename_i good
  obtain ⟨result,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i finished
  have eq := Option.some.inj ok
  subst r
  have ticks := replay_ticks ran
  obtain ⟨start,bs,_,_⟩ := good
  obtain ⟨hs,endBs,_,endStack,endScopes⟩ := finished
  simp only [List.isEmpty_iff] at endStack endScopes
  simp only [Cursor.atSample,Sample.handle,start,hs,bs,endBs,endStack,endScopes,Cursor.initial] at ticks
  apply LoggedExec.issue
  have complete := Ticks.deliver (op:=.check w goal) (cont:=fun _ => .accept) ticks
    (LoggedExec.deliver (op:=.check w goal) () trivial LoggedExec.done)
  simpa [CallTrace.Execution,Call.start] using complete

#print axioms accepts_sound
end Omega.DriverFlow.RecordedScheduler
