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

-- Only Convert has the direct arm. CheckConversion still infers the carrier.
def directPair : DriverFlow.Rule × DriverScope.Rule :=
  (⟨.op "Convert" .converted,[],.delivered .converted⟩,⟨none,false,[]⟩)

def hasDirect := DriverFlow.Compiled.program.contains directPair.1

-- The physical handles include their generations. A successful immediate
-- delivery leaves the entire cursor and the observed frame payloads alone.
def directReturn [DecidableEq H] (cur : Cursor C H) (before after : Sample H) :
    Option (Cursor C H × List (Write C H)) :=
  match before.action with
  | .convert left right _ =>
    if left = right ∧ after.action = .converted true ∧ before.frames = after.frames ∧
        before.bindings = after.bindings then some (cur,[]) else none
  | _ => none

theorem directReturn_iff [DecidableEq H] {cur : Cursor C H} {before after : Sample H} :
    directReturn cur before after = some ans ↔
      (∃ k carrier, before.action = .convert k k carrier) ∧ after.action = .converted true ∧
        before.frames = after.frames ∧ before.bindings = after.bindings ∧ ans = (cur,[]) := by
  cases old : before.action <;> simp [directReturn,old]
  grind

-- On a build with the early return, equal handles cannot take the longer
-- carrier path. The pinned compiler predates that arm and always infers it.
def fallback [DecidableEq H] (available : Bool) : Action H → Action H → Bool
  | .convert l r c,.infer h .. => !(available && l == r) && c == h
  | .convert ..,_ => false
  | _,_ => true

theorem fallback_iff [DecidableEq H] {l r c h : H} :
    fallback available (.convert l r c) (.infer h closed scope) = true ↔
      (available = false ∨ l ≠ r) ∧ c = h := by
  cases available <;> simp [fallback]


-- Values erased by Handles.Point remain available in the observed tick.
-- This implication only has content when Convert immediately delivers.
private structure ConvertPost (rules : Rules) (i : Nat) (cur : Cursor C H) (before after : Sample H)
    (ans : Cursor C H × List (Write C H)) : Prop where
  direct : ∀ {left right carrier answer}, before.action = .convert left right carrier →
    after.action = .converted answer →
    rules.routes[i]? = some directPair ∧ left = right ∧ answer = true ∧ before.frames = after.frames ∧
      before.bindings = after.bindings ∧ ans = (cur,[])
  carrier : ∀ {left right carrier term closed scope}, before.action = .convert left right carrier →
    after.action = .infer term closed scope → (hasDirect = false ∨ left ≠ right) ∧ term = carrier

private abbrev Checked [DecidableEq H] (host : Host H C H) (cur : Cursor C H)
    (before after : Sample H) (ans : Cursor C H × List (Write C H)) :=
  Handles.Step Handles.Compiled.operands DriverFlow.Compiled.program (cur.atSample host before)
    (ans.1.atSample host after) ans.2 ∧ DriverScope.Step DriverScope.Compiled.program
    (before.bindings,cur.scopes) (after.bindings,ans.1.scopes)

private def step [DecidableEq H] (rules : Rules) (host : Host H C H) (cur : Cursor C H)
    (before after : Sample H) (i : Nat) :
    Option {ans // Checked host cur before after ans ∧ ConvertPost rules i cur before after ans} := do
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
        if direct : pair = directPair then
          match hit : directReturn cur before after with
          | none => none
          | some ans =>
            have facts := directReturn_iff.mp hit
            have member : directPair.1 ∈ DriverFlow.Compiled.program ∧
                directPair.2 ∈ DriverScope.Compiled.program := direct ▸ mem
            have control : Handles.Step Handles.Compiled.operands DriverFlow.Compiled.program
                (cur.atSample host before) (cur.atSample host after) [] := by
              obtain ⟨⟨k,c,start⟩,finish,_⟩ := facts
              simp only [Cursor.atSample,Sample.handle,start,finish]
              exact .fresh directPair.1 member.1 rfl (by decide) rfl
            have scope : DriverScope.Step DriverScope.Compiled.program
                (before.bindings,cur.scopes) (after.bindings,cur.scopes) := by
              rw [facts.2.2.2.1]
              exact .run directPair.2 member.2 rfl rfl .done
            have checked : ConvertPost rules i cur before after (cur,[]) := by
              constructor
              · intro l r carrier answer started finished
                obtain ⟨⟨k,c,start⟩,finish,frames,bindings,_⟩ := facts
                rw [started] at start
                rw [finished] at finish
                cases start
                cases finish
                exact ⟨(List.getElem?_eq_getElem h).trans (congrArg some direct),rfl,rfl,frames,bindings,rfl⟩
              · intro _ _ _ _ _ _ _ inferred
                rw [facts.2.1] at inferred
                contradiction
            return ⟨(cur,[]),⟨control,scope⟩,checked⟩
        else
          if routed : fallback hasDirect before.action after.action then
            have checked : ConvertPost rules i cur before after (⟨u.stack,next,u.table⟩,u.writes) := by
              constructor
              · intro l r carrier answer start finish
                simp [fallback,start,finish] at routed
              · intro l r carrier term closed scope start inferred
                rw [start,inferred] at routed
                exact ⟨(fallback_iff.mp routed).1,(fallback_iff.mp routed).2.symm⟩
            return ⟨(⟨u.stack,next,u.table⟩,u.writes),⟨ObservedHandleStep.single_sound mem.1 one,
              DriverScope.ObservedScopeStep.advanceRule_sound mem.2 two⟩,checked⟩
          else none
  else none

-- This exposes the tick that walk uses, along with its exact result.
def tick [DecidableEq H] (rules : Rules) (host : Host H C H) (cur : Cursor C H)
    (before after : Sample H) (i : Nat) :=
  (step rules host cur before after i).map Subtype.val

theorem tick_direct [DecidableEq H] {rules : Rules} {host : Host H C H} {cur : Cursor C H}
    {a b : Sample H} (start : a.action = .convert left right carrier) (finish : b.action = .converted answer)
    (accepted : tick rules host cur a b i = some ans) :
    rules.routes[i]? = some directPair ∧ left = right ∧ answer = true ∧ a.frames = b.frames ∧
      a.bindings = b.bindings ∧ ans = (cur,[]) := by
  obtain ⟨⟨_,_,checked⟩,_,rfl⟩ := Option.map_eq_some_iff.mp accepted
  exact checked.direct start finish

theorem tick_carrier [DecidableEq H] {rules : Rules} {host : Host H C H} {cur : Cursor C H}
    {a b : Sample H} (start : a.action = .convert left right carrier) (infer : b.action = .infer h closed scope)
    (accepted : tick rules host cur a b i = some ans) : (hasDirect = false ∨ left ≠ right) ∧ h = carrier := by
  obtain ⟨⟨_,_,checked⟩,_,rfl⟩ := Option.map_eq_some_iff.mp accepted
  exact checked.carrier start infer

namespace Example
private abbrev H := Nat × Nat
private def left : H := (7,2)
private def stale : H := (7,3)
private def carrier : H := (9,1)
private def waiting : Frame H := ⟨"CheckScope",some 1,[],none⟩
private def atPoint (a : Action H) : Sample H := ⟨a,[waiting],[left]⟩
private def cur : Cursor Unit H := ⟨[],[.saved [left]], fun _ => some carrier⟩

theorem direct_controls :
    directReturn cur (atPoint (.convert left left carrier)) (atPoint (.converted true)) = some (cur,[]) ∧
    directReturn cur (atPoint (.convert left left carrier)) (atPoint (.converted false)) = none ∧
    directReturn cur (atPoint (.convert left stale carrier)) (atPoint (.converted true)) = none ∧
    directReturn cur (atPoint (.convert left left carrier)) {atPoint (.converted true) with bindings := [stale]} = none ∧
    directReturn cur (atPoint (.convert left left carrier)) {atPoint (.converted true) with frames := []} = none ∧
    fallback true (.convert left left carrier) (.infer carrier true 0) = false ∧
    fallback true (.convert left stale carrier) (.infer carrier true 0) = true ∧
    fallback true (.convert left stale carrier) (.infer stale true 0) = false ∧
    fallback false (.convert left left carrier) (.infer carrier true 0) = true := by
  repeat' constructor
end Example

-- Each transition uses the handle and binding projections of one MIR path.
-- The initial table and every cache write come from the preceding transition.
private def walk [DecidableEq H] (rules : Rules) (host : Host H C H) (cur : Cursor C H)
    (s : Sample H) (rest : List (List Nat × Sample H)) :
    Option {r : Result C H // Ticks host (s.bindings,cur.scopes) (cur.atSample host s)
      (r.last.bindings,r.cursor.scopes) (r.cursor.atSample host r.last) r.writes r.events} :=
  match rest with
  | [] => some ⟨⟨s,cur,[],[]⟩,.stop⟩
  | (candidates,t)::more => do
    let ⟨(next,added),control,scope⟩ ← candidates.findSome? fun i =>
      (step rules host cur s t i).map fun u => (⟨u.val,u.property.1⟩ : {ans // Checked host cur s t ans})
    let ⟨later,replayed⟩ ← walk rules host next t more
    return ⟨⟨later.last,later.cursor,later.writes ++ added,CallTrace.event s.bindings (cur.atSample host s) ++ later.events⟩,
      .next control scope replayed⟩

def replay [DecidableEq H] (rules : Rules) (host : Host H C H) (trace : Trace H) :=
  (walk rules host Cursor.initial trace.first trace.steps).map Subtype.val

private theorem walk_direct_adjacent [DecidableEq H] {rules : Rules} {host : Host H C H}
    (rest : List (List Nat × Sample H)) {cur : Cursor C H} {s before after : Sample H}
    (ran : (walk rules host cur s rest).isSome = true)
    (adjacent : (before,after) ∈ (s :: rest.map Prod.snd).zip (rest.map Prod.snd))
    (start : before.action = .convert left right carrier) (finish : after.action = .converted answer) :
    left = right ∧ answer = true ∧ before.frames = after.frames ∧ before.bindings = after.bindings := by
  induction rest generalizing cur s with
  | nil => simp at adjacent
  | cons pair rest ih =>
    obtain ⟨candidates,t⟩ := pair
    obtain ⟨_,completed⟩ := Option.isSome_iff_exists.mp ran
    simp only [walk] at completed
    obtain ⟨⟨⟨next,added⟩,_⟩,selected,tail⟩ := Option.bind_eq_some_iff.mp completed
    change (before,after) ∈ (s,t) :: (t :: rest.map Prod.snd).zip (rest.map Prod.snd) at adjacent
    rcases List.mem_cons.mp adjacent with first | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj first
      obtain ⟨i,_,chosen⟩ := List.exists_of_findSome?_eq_some selected
      obtain ⟨u,stepped,_⟩ := Option.map_eq_some_iff.mp chosen
      have ok : tick rules host cur before after i = some u.val := by simp [tick,stepped]
      obtain ⟨_,same,yes,frames,bindings,_⟩ := tick_direct start finish ok
      exact ⟨same,yes,frames,bindings⟩
    · obtain ⟨_,went,_⟩ := Option.bind_eq_some_iff.mp tail
      exact ih (Option.isSome_iff_exists.mpr ⟨_,went⟩) later

theorem replay_direct_adjacent [DecidableEq H] {rules : Rules} {host : Host H C H} {trace : Trace H}
    (ran : replay rules host trace = some result)
    (adjacent : (before,after) ∈ trace.samples.zip trace.samples.tail)
    (start : before.action = .convert left right carrier) (finish : after.action = .converted answer) :
    left = right ∧ answer = true ∧ before.frames = after.frames ∧ before.bindings = after.bindings := by
  obtain ⟨_,done,_⟩ := Option.map_eq_some_iff.mp ran
  exact walk_direct_adjacent trace.steps (Option.isSome_iff_exists.mpr ⟨_,done⟩) adjacent start finish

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

theorem direct_adjacent [DecidableEq H] {rules : Rules} {host : Host H C H} {trace : Trace H}
    (accepted : accepts rules host w goal trace = some result)
    (adjacent : (before,after) ∈ trace.samples.zip trace.samples.tail)
    (start : before.action = .convert left right carrier) (finish : after.action = .converted answer) :
    left = right ∧ answer = true ∧ before.frames = after.frames ∧ before.bindings = after.bindings := by
  unfold accepts at accepted
  split at accepted <;> try contradiction
  obtain ⟨_,ran,_⟩ := Option.bind_eq_some_iff.mp accepted
  exact replay_direct_adjacent ran adjacent start finish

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
#print axioms replay_direct_adjacent
#print axioms direct_adjacent
#print axioms tick_direct
#print axioms tick_carrier
#print axioms fallback_iff
#print axioms Example.direct_controls
end Omega.DriverFlow.RecordedScheduler
