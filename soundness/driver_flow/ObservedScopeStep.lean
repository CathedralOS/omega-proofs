import Scheduler
import Scopes

namespace Omega.DriverScope.ObservedScopeStep

structure PhysicalFrame where
  name : String
  «prefix» : Option Nat
  deriving DecidableEq, Repr

structure Snapshot (H : Type) where
  bindings : List H
  frames : List PhysicalFrame

-- The observer reads a numeric saved prefix from each live Rust frame. The
-- checker retains the corresponding vector, so a later restore must recover
-- the same binders and a guarded frame must have a saved prefix below it.
private def framesFit [DecidableEq H] (mode : String → Option Mode) (bindings : List H) :
    List PhysicalFrame → List (Slot H) → Bool
  | [],[] => true
  | frame::frames,slot::slots =>
    (match mode frame.name,frame.prefix,slot with
    | some .plain,none,.plain => true
    | some .guarded,none,.guarded => (floor slots).isSome
    | some .saved,some n,.saved saved =>
      n == saved.length && decide (n ≤ bindings.length) && bindings.take n == saved
    | _,_,_ => false) && framesFit mode bindings frames slots
  | _,_ => false

private def pushedMode : Action → Option Mode
  | .push m => some m
  | .write _ => none

private def controlMatches (mode : String → Option Mode) (control : DriverFlow.Rule) (r : Rule)
    (before after : List PhysicalFrame) : Bool := (do
  let tail ← match control.source with
    | .op .. => do
      guard r.source.isNone
      pure before
    | .frame f => do
      let top::tail := before | none
      guard (top.name == f.name)
      let m ← mode f.name
      guard (r.source == some m)
      pure tail
  guard (!r.transfer || r.actions.isEmpty)
  let pushed ← control.pushed.mapM (fun f => mode f.name)
  guard (pushed == (if r.transfer then [.saved] else r.actions.filterMap pushedMode))
  guard (after.map PhysicalFrame.name == (control.pushed.map DriverFlow.Frame.name).reverse ++ tail.map PhysicalFrame.name)
  guard (after.drop control.pushed.length == tail)
  pure () : Option Unit).isSome

-- On an append the next binder comes from the observed output vector at its
-- exact position. The final vector is compared in full after all edits.
private def runWrites (target : List H) (before : List H) :
    (edits : List Write) → Option { after : List H // Writes edits before after }
  | [] => some ⟨before,.done⟩
  | .append::es => do
    let h ← target[before.length]?
    let ⟨after,rest⟩ ← runWrites target (before++[h]) es
    return ⟨after,.append h rest⟩
  | .clear::es => do
    let ⟨after,rest⟩ ← runWrites target [] es
    return ⟨after,.clear rest⟩

private abbrev ScopeState (H : Type) := List H × List (Slot H)

private def runEffects (target : List H) (bs : List H) (stack : List (Slot H)) :
    (actions : List Action) → Option { s : ScopeState H // Effects actions bs stack s.1 s.2 }
  | [] => some ⟨(bs,stack),.done⟩
  | .push .plain::as => do
    let ⟨s,rest⟩ ← runEffects target bs (.plain::stack) as
    return ⟨s,.plain rest⟩
  | .push .guarded::as => do
    let ⟨s,rest⟩ ← runEffects target bs (.guarded::stack) as
    return ⟨s,.guarded rest⟩
  | .push .saved::as => do
    let ⟨s,rest⟩ ← runEffects target bs (.saved bs::stack) as
    return ⟨s,.save rest⟩
  | .write edits::as => do
    let ⟨intermediate,wrote⟩ ← runWrites target bs edits
    let ⟨s,rest⟩ ← runEffects target intermediate stack as
    return ⟨s,.write wrote rest⟩

private def runScope (r : Rule) (bs target : List H) (stack : List (Slot H)) :
    Option { s : ScopeState H // Step [r] (bs,stack) s } :=
  match src : r.source,transfer : r.transfer,stack with
  | none,false,tail => do
    let ⟨s,e⟩ ← runEffects target bs tail r.actions
    return ⟨s,.run r (by simp) src transfer e⟩
  | some .plain,false,.plain::tail => do
    let ⟨s,e⟩ ← runEffects target bs tail r.actions
    return ⟨s,.plain r (by simp) src transfer e⟩
  | some .guarded,false,.guarded::tail => do
    let ⟨s,e⟩ ← runEffects target bs tail r.actions
    return ⟨s,.guarded r (by simp) src transfer e⟩
  | some .saved,false,.saved saved::tail => do
    let ⟨s,e⟩ ← runEffects target (bs.take saved.length) tail r.actions
    return ⟨s,.restore r (by simp) src transfer e⟩
  | some .saved,true,.saved saved::tail =>
    some ⟨(bs,.saved saved::tail),.transfer r (by simp) src transfer⟩
  | _,_,_ => none

private def certified [DecidableEq H] (frameMode : String → Option Mode) (control : DriverFlow.Rule)
    (r : Rule) (before after : Snapshot H) (stack : List (Slot H)) :
    Option { next : List (Slot H) // Step [r] (before.bindings,stack) (after.bindings,next) } := do
  guard (framesFit frameMode before.bindings before.frames stack)
  guard (controlMatches frameMode control r before.frames after.frames)
  let ⟨(bs,slots),checked⟩ ← runScope r before.bindings after.bindings stack
  guard (framesFit frameMode after.bindings after.frames slots)
  if eq : bs = after.bindings then return ⟨slots,eq ▸ checked⟩ else none

def advanceRule [DecidableEq H] (frameMode : String → Option Mode) (control : DriverFlow.Rule)
    (r : Rule) (before after : Snapshot H) (stack : List (Slot H)) : Option (List (Slot H)) :=
  (certified frameMode control r before after stack).map Subtype.val

private theorem inProgram {s t : ScopeState H} {r : Rule} (member : r ∈ program)
    (proof : Step [r] s t) : Step program s t := by
  cases proof with
  | run rule mem src tr eff => exact .run rule ((List.mem_singleton.mp mem) ▸ member) src tr eff
  | plain rule mem src tr eff => exact .plain rule ((List.mem_singleton.mp mem) ▸ member) src tr eff
  | guarded rule mem src tr eff => exact .guarded rule ((List.mem_singleton.mp mem) ▸ member) src tr eff
  | restore rule mem src tr eff => exact .restore rule ((List.mem_singleton.mp mem) ▸ member) src tr eff
  | transfer rule mem src tr => exact .transfer rule ((List.mem_singleton.mp mem) ▸ member) src tr

theorem advanceRule_sound [DecidableEq H] {frameMode : String → Option Mode} {control : DriverFlow.Rule}
    {r : Rule} {program : List Rule} {before after : Snapshot H} {stack next : List (Slot H)}
    (member : r ∈ program) (ok : advanceRule frameMode control r before after stack = some next) :
    Step program (before.bindings,stack) (after.bindings,next) := by
  obtain ⟨⟨_,proof⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact inProgram member proof


namespace Example

private def mode : String → Option Mode
  | "FormationDomain" => some .plain
  | "FormationCodomain" | "CheckScope" => some .saved
  | "CheckLambdaDomain" => some .guarded
  | _ => none

private def domain : DriverFlow.Frame := ⟨"FormationDomain",some .inferred,.inferred⟩
private def codomain : DriverFlow.Frame := ⟨"FormationCodomain",some .inferred,.inferred⟩
private def enter : DriverFlow.Rule := ⟨.frame domain,[codomain],.run "Infer" .inferred⟩
private def close : DriverFlow.Rule := ⟨.frame codomain,[],.delivered .inferred⟩
private def opened : Snapshot Nat := ⟨[2],[⟨domain.name,none⟩]⟩
private def extended : Snapshot Nat := ⟨[2,5],[⟨codomain.name,some 1⟩]⟩
private def appendRule : Rule := ⟨some .plain,false,[.push .saved,.write [.append]]⟩
private def restoreRule : Rule := ⟨some .saved,false,[]⟩

-- Equal vector lengths cannot hide a substituted binder. The physical frame
-- also has to record the length before the append, not the extended length.
theorem saved_prefix_checked :
    advanceRule mode enter appendRule opened extended [.plain] = some [.saved [2]] ∧
    advanceRule mode enter appendRule opened {extended with frames := [⟨codomain.name,some 2⟩]} [.plain] = none ∧
    advanceRule mode close restoreRule extended ⟨[2],[]⟩ [.saved [2]] = some [] ∧
    advanceRule mode close restoreRule extended ⟨[5],[]⟩ [.saved [2]] = none ∧
    advanceRule mode close restoreRule extended ⟨[2],[]⟩ [.saved [5]] = none := by
  repeat' constructor

private def scopeFrame : DriverFlow.Frame := ⟨"CheckScope",some .checked,.checked⟩
private def guardedFrame : DriverFlow.Frame := ⟨"CheckLambdaDomain",some .inferred,.checked⟩
private def begin : DriverFlow.Rule := ⟨.op "CheckFormed" .checked,[scopeFrame,guardedFrame],.run "Infer" .inferred⟩
private def guardRule : Rule := ⟨none,false,[.push .saved,.push .guarded]⟩

theorem guarded_frames_checked :
    let before : Snapshot Nat := ⟨[2],[]⟩
    let saved : PhysicalFrame := ⟨scopeFrame.name,some 1⟩
    let protectedFrame : PhysicalFrame := ⟨guardedFrame.name,none⟩
    advanceRule mode begin guardRule before ⟨[2],[protectedFrame,saved]⟩ [] = some [.guarded,.saved [2]] ∧
    advanceRule mode begin guardRule before ⟨[2],[saved,protectedFrame]⟩ [] = none ∧
    advanceRule mode begin ⟨none,false,[.push .guarded,.push .saved]⟩ before ⟨[2],[protectedFrame,saved]⟩ [] = none := by
  repeat' constructor

#print axioms saved_prefix_checked
#print axioms guarded_frames_checked
end Example

#print axioms advanceRule_sound
end Omega.DriverScope.ObservedScopeStep
