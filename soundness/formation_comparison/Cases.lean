import PairExamples
import SemanticCertificate
import FunctionCertificate
import FunctionEta
import FunctionEtaCertificate
import NeutralConversion

open Omega.Dependent Omega.FormationTyping

namespace Omega.FormationComparison

private def level : Level → String
  | .lit i => "l " ++ toString i
  | .param i => "p " ++ toString i
  | .next l => "s " ++ level l
  | .join l r => "m " ++ level l ++ " " ++ level r

private def term : Tm n → String
  | .var i => "v " ++ toString i.val
  | .univ .relevant l => "T " ++ level l
  | .univ .strict l => "S " ++ level l
  | .pi a b => "P " ++ term a ++ " " ++ term b
  | .lam a b => "L " ++ term a ++ " " ++ term b
  | .app a b => "A " ++ term a ++ " " ++ term b

private def context : Ctx n → List String
  | .empty => []
  | .ext Γ A => context Γ ++ [term A]

private def infer (u : Nat) (Γ : Ctx n) (t : Tm n) :=
  Ordinary.engine u (ConversionDecision.decision 32) 32 Γ t 256

private def checkContext (u : Nat) : Ctx n → Bool
  | .empty => true
  | .ext Γ A => checkContext u Γ && (asSort (infer u Γ A)).isSome

private inductive Expected (n : Nat) where
  | accept (type : Tm n)
  | argument (domain actual : Tm n)
  | nonfunction (actual : Tm n)
  | unboundLevel (index : Nat)

private def emit (name : String) (u : Nat) (Γ : Ctx n) (t : Tm n) (expected : Expected n) : IO Unit := do
  unless checkContext u Γ do throw (IO.userError s!"{name}: ill-formed prefix")
  let result := (infer u Γ t).map Prod.fst
  let outcome ← match expected,result with
    | .accept want,some got =>
      if term want != term got then throw (IO.userError s!"{name}: expected {term want}, got {term got}")
      else pure ("ok " ++ term got)
    | .argument dom actual,none => pure ("argument " ++ term dom ++ " " ++ term actual)
    | .nonfunction actual,none => pure ("nonfunction " ++ term actual)
    | .unboundLevel i,none => pure ("level " ++ toString i)
    | _,_ => throw (IO.userError s!"{name}: wrong acceptance")
  IO.println (String.intercalate "\t" [name,toString u,String.intercalate "|" (context Γ),term t,outcome])

private abbrev U : Tm n := .univ .relevant (.lit 0)
private abbrev V : Tm n := .univ .relevant (.lit 1)
-- In the exposed Pi, the result family is Π (x : X), X. Its free X must
-- become whichever actual operand the application selects in the outer context.
private abbrev hiddenPi : Tm n :=
  .app (.app (.lam V (.lam V (.pi U (.pi (.var 0) (.var 1))))) U) U
private abbrev hiddenU : Tm n := .app (.lam V (.var 0)) U
private abbrev Γ : Ctx 3 := .ext (.ext (.ext .empty hiddenPi) hiddenU) hiddenU

def fixtures : IO Unit := do
  emit "first-operand" 0 Γ (.app (.var 2) (.var 1)) (.accept (.pi (.var 1) (.var 2)))
  emit "second-operand" 0 Γ (.app (.var 2) (.var 0)) (.accept (.pi (.var 0) (.var 1)))
  emit "wrong-operand" 0 Γ (.app (.var 2) U) (.argument U V)
  emit "nonfunction" 0 Γ (.app U (.var 0)) (.nonfunction V)
  emit "nested-lambda" 0 .empty (.lam V (.lam (.var 0) (.var 0))) (.accept (.pi V (.pi (.var 0) (.var 1))))
  let symbolic : Tm 0 := .pi (.univ .strict (.param 0)) (.univ .relevant (.lit 2))
  emit "symbolic-universes" 1 .empty symbolic (.accept (.univ .relevant (.join (.next (.param 0)) (.lit 3))))
  emit "unbound-level" 0 .empty symbolic (.unboundLevel 0)

private inductive Receipt where
  | accepted
  | changedKey
  | wrongType {n : Nat} (expected actual : Tm n)
  | wrongArgument {n : Nat} (expected actual : Tm n)

private def writeCertificate (name : String) (request attached witness : Tm 0) (outcome : String) : IO Unit :=
  IO.println (String.intercalate "\t" [name,term request,term attached,term witness,outcome])

private def reportCertificate (name : String) (request attached witness : Tm 0)
    (decision : Option Nat) (want : Receipt) : IO Unit := do
  let semantic := SpineInference.sameTerm request attached &&
    (Consistency.SemanticCertificate.checkClosed 32 32 32 32 256 witness attached).isSome
  unless semantic == decision.isSome do
    throw (IO.userError s!"{name}: semantic and syntactic certificate checks disagree")
  let observed ← match decision, want with
    | some _, .accepted => pure "accepted"
    | none, .changedKey => pure "carrier"
    | none, .wrongType ex ac => pure ("type " ++ term ex ++ " " ++ term ac)
    | none, .wrongArgument ex ac => pure ("argument " ++ term ex ++ " " ++ term ac)
    | _,_ => throw (IO.userError s!"{name}: wrong certificate decision")
  writeCertificate name request attached witness observed

-- Require an independent run with the extended comparator disabled. Only
-- the source-derived comparator can establish the final type in this mode.
private def projected (name : String) (request attached witness : Tm 0) (want : Receipt) : IO Unit := do
  let actual := (FunctionEtaCertificate.receiveWith .projected 32 32 32 32 request attached witness 256).isSome
  let expected := match want with | .accepted => true | _ => false
  unless actual == expected do throw (IO.userError s!"{name}: projected receiver disagrees")

private def emitCertificate (name : String) (request attached witness : Tm 0) (want : Receipt) : IO Unit := do
  projected name request attached witness want
  reportCertificate name request attached witness (Certificate.receive 32 32 32 request attached witness 256) want

def certificates : IO Unit := do
  let identity : Tm 0 := .lam V (.lam (.var 0) (.var 0))
  let attached : Tm 0 := .pi V (.pi (.var 0) (.var 1))
  -- The caller chooses its own closed request. The other request would
  -- require an inhabitant of every type, including an empty one.
  let request : Tm 0 := .pi V (.pi (.var 0) (.var 1))
  let everyType : Tm 0 := .pi V (.var 0)
  emitCertificate "cert-identity" request attached identity .accepted
  emitCertificate "cert-changed-request" everyType attached identity .changedKey
  emitCertificate "cert-matched-false" everyType everyType identity
    (.wrongType (n := 1) (.var 0) (.pi (.var 0) (.var 1)))
  let valid : Tm 0 := .app (.lam V U) U
  have : Omega.IndexTyping.Head.run 1 valid [] = some (U,0) := rfl
  emitCertificate "cert-valid-annotation" (.pi U U) (.pi U U) (.lam valid (.var 0)) .accepted
  let malformed : Tm 0 := .app (.lam U U) U
  have : Omega.IndexTyping.Head.run 1 malformed [] = some (U,0) := rfl
  -- The discarded operand is Type 0, which inhabits Type 1, not Type 0.
  emitCertificate "cert-bad-annotation" (.pi U U) (.pi U U) (.lam malformed (.var 0))
    (.wrongArgument (n := 0) U V)

private inductive EtaExpected where
  | equal | different | invalidLeft | invalidRight
  deriving BEq

private def emitEta (name : String) (Γ : Ctx n) (lhs rhs shared : Tm n) (expect : EtaExpected) : IO Unit := do
  unless checkContext 0 Γ && (asSort (infer 0 Γ shared)).isSome do throw (IO.userError s!"{name}: invalid context or shared type")
  let checkOperand := fun t => (Certificate.checkType 0 32 32 32 Γ t shared 256).isSome
  if checkOperand lhs != (expect != .invalidLeft) || checkOperand rhs != (expect != .invalidRight) then
    throw (IO.userError s!"{name}: unexpected operand typing")
  let equal := (FunctionEta.publicCompare 0 32 32 32 32 Γ lhs rhs shared 256).isSome
  unless equal == (expect == .equal) do throw (IO.userError s!"{name}: unexpected Lean conversion")
  let outcome := match expect with
    | .equal => "equal"
    | .different => "different"
    | .invalidLeft | .invalidRight => "ill-typed " ++ term shared ++ " " ++ term (V : Tm n)
  IO.println (String.intercalate "\t" [name,"0",String.intercalate "|" (context Γ),term lhs,term rhs,term shared,outcome])

private abbrev dependentFn : Tm n := .pi V (.pi (.var 0) (.var 1))
private abbrev functions : Ctx 2 := .ext (.ext .empty dependentFn) dependentFn
private abbrev expanded (f : Fin 4) : Tm 2 := .lam V (.lam (.var 0) (.app (.app (.var f) (.var 1)) (.var 0)))

def eta : IO Unit := do
  let f : Tm 2 := .var 1
  -- In the body, the binders for X and x shift f to index 3 and g to 2.
  -- Both remain well typed. Only index 3 expands the requested function.
  let wrapF := expanded 3
  let wrapG := expanded 2
  emitEta "eta-left" functions wrapF f dependentFn .equal
  emitEta "eta-right" functions f wrapF dependentFn .equal
  emitEta "eta-other-left" functions wrapG f dependentFn .different
  emitEta "eta-other-right" functions f wrapG dependentFn .different
  emitEta "eta-under-lambda" functions (.lam V (.app (.var 2) (.var 0))) wrapF dependentFn .equal
  emitEta "eta-ill-left" functions U f dependentFn .invalidLeft
  emitEta "eta-ill-right" functions f U dependentFn .invalidRight

private abbrev D : Tm n := .pi U U
private abbrev familyType : Tm n := .pi D U
private abbrev premise : Tm 3 := .app (.var 2) (.var 1)
private abbrev projectEvidence : Tm 0 :=
  .lam familyType (.lam D (.lam D (.lam premise (.var 0))))

-- Index 3 under the eta binder denotes f, and 2 denotes g.
private abbrev fiber (which : Fin 5) : Tm 4 := .app (.var 3) (.lam U (.app (.var which) (.var 0)))
private abbrev telescope (conclusion : Tm 4) : Tm 0 :=
  .pi familyType (.pi D (.pi D (.pi premise conclusion)))
private abbrev statement (which : Fin 5) : Tm 0 := telescope (fiber which)
private abbrev directFiber : Tm 4 := .app (.var 3) (.var 2)

private def etaCertificate (name : String) (request attached : Tm 0) (want : Receipt) : IO Unit := do
  projected name request attached projectEvidence want
  reportCertificate name request attached projectEvidence
    (FunctionEtaCertificate.receive 32 32 32 32 request attached projectEvidence 256) want

def etaCertificates : IO Unit := do
  -- Both statements are sorted. Obtaining the positive result requires
  -- comparing the arguments to F by eta in the final check of p.
  unless (asSort (infer 0 .empty (statement 3))).isSome &&
      (asSort (infer 0 .empty (statement 2))).isSome do
    throw (IO.userError "ill-formed family statement")
  let direct := telescope directFiber
  unless (Certificate.receive 32 32 32 direct direct projectEvidence 256).isSome do
    throw (IO.userError "the witness should check directly at F f")
  if (Certificate.receive 32 32 32 (statement 3) (statement 3) projectEvidence 256).isSome then
    throw (IO.userError "the beta-only receiver unexpectedly accepted this witness")
  etaCertificate "cert-family-eta" (statement 3) (statement 3) .accepted
  etaCertificate "cert-family-changed-request" (statement 2) (statement 3) .changedKey
  etaCertificate "cert-family-matched-false" (statement 2) (statement 2)
    (.wrongType (n := 4) (fiber 2) directFiber)

namespace StrictFamily

private abbrev sort₀ (kind : Kind) : Tm n := .univ kind (.lit 0)

-- In the context P,F,p,q the two distinct types F p and F q are
-- represented by the very same applications in both implementations.
private abbrev Fp : Tm 4 := .app (.var 2) (.var 1)
private abbrev Fq : Tm 4 := .app (.var 2) (.var 0)
private abbrev finalP : Tm 5 := .app (.var 3) (.var 2)
private abbrev finalQ : Tm 5 := .app (.var 3) (.var 1)

private def statement (k fSort : Kind) (wType : Tm 4) (result : Tm 5) : Tm 0 :=
  .pi (sort₀ k) (.pi (.pi (.var 0) (sort₀ fSort)) (.pi (.var 1) (.pi (.var 2) (.pi wType result))))

private abbrev witness : Tm 0 := .lam (sort₀ .strict) (.lam (.pi (.var 0) U)
  (.lam (.var 1) (.lam (.var 2) (.lam Fp (.var 0)))))
private abbrev witnessRelevant : Tm 0 := .lam U (.lam (.pi (.var 0) U)
  (.lam (.var 1) (.lam (.var 2) (.lam Fp (.var 0)))))
private abbrev witnessStrictOutput : Tm 0 := .lam U (.lam (.pi (.var 0) (sort₀ .strict))
  (.lam (.var 1) (.lam (.var 2) (.lam Fp (.var 0)))))

private inductive Expected where
  | accepted | changedKey | mismatch (want actual : Tm 5) | argument (want actual : Tm 4)

private def emitStrict (name : String) (request attached witness : Tm 0) (want : Receipt) : IO Unit := do
  projected name request attached witness want
  reportCertificate name request attached witness
    (FunctionEtaCertificate.receive 32 32 32 32 request attached witness 256) want

def certificates : IO Unit := do
  let strict := statement .strict .relevant Fp finalQ
  let relevant := statement .relevant .relevant Fp finalQ
  let strictResult := statement .relevant .strict Fp finalQ
  let changed := statement .strict .relevant Fp finalP
  let bad : Tm 4 := .app (.var 2) (.var 2)
  let badWitness : Tm 0 := .lam (sort₀ .strict) (.lam (.pi (.var 0) U)
    (.lam (.var 1) (.lam (.var 2) (.lam bad (.var 0)))))
  for goal in [strict,relevant,strictResult,changed] do
    unless (asSort (infer 0 .empty goal)).isSome do throw (IO.userError "unformed test statement")
  emitStrict "cert-strict-family" strict strict witness .accepted
  emitStrict "cert-relevant-family" relevant relevant witnessRelevant (.wrongType finalQ finalP)
  emitStrict "cert-strict-changed-key" changed strict witness .changedKey
  emitStrict "cert-relevant-p-strict-output" strictResult strictResult witnessStrictOutput (.wrongType finalQ finalP)
  emitStrict "cert-strict-invalid-operand" strict strict badWitness (.wrongArgument (n := 4) (.var 3) (.pi (.var 3) U))

end StrictFamily

namespace NeutralApplication

private abbrev hiddenReturn : Tm n := .app (.lam V (.pi U U)) U
-- In Γ, p and q are proofs of the same strict P. The functions h and k
-- take either proof and return the same fixed (beta-hidden) function type.
private abbrev proofs : Ctx 3 := .ext (.ext (.ext .empty (.univ .strict (.lit 0))) (.var 0)) (.var 1)
private abbrev heads : Ctx 5 := .ext (.ext proofs (.pi (.var 2) hiddenReturn)) (.pi (.var 3) hiddenReturn)
private abbrev locals : Ctx 7 := .ext (.ext heads U) U

private abbrev source : Tm 7 := .app (.app (.var 3) (.var 5)) (.var 1)
private abbrev target (head leaf : Fin 7) : Tm 7 :=
  .app (.app (.var head) (.var 4)) (.app (.lam U (.var 0)) (.var leaf))

-- Here h's intermediate function depends on its first argument through F.
private abbrev depFamily : Ctx 2 := .ext (.ext .empty U) (.pi (.var 0) U)
private abbrev depHead : Ctx 3 := .ext depFamily (.pi (.var 1) (.pi (.app (.var 1) (.var 0)) U))
private abbrev depLocals : Ctx 5 := .ext (.ext depHead (.var 2)) (.app (.var 2) (.var 0))
private abbrev reduced : Tm 5 := .var 1
private abbrev redex : Tm 5 := .app (.lam (.var 4) (.var 0)) reduced
private abbrev dependentHead (arg : Tm 5) := Tm.app (.var 2) arg
private abbrev dependentApp (arg : Tm 5) := Tm.app (dependentHead arg) (.var 0)

-- Counting is internal to the Lean comparison. Public Rust exposes a
-- conversion verdict, with no counter for right-function typing queries.
private def noRightRecheck (Γ : Ctx n) (lhs rhs : Tm n) : IO Unit := do
  unless FunctionEta.publicRechecks 0 32 32 32 32 Γ lhs rhs U 256 == some 0 do
    throw (IO.userError "a successful neutral comparison rechecked its right function")

def fixtures : IO Unit := do
  let matched := target 3 1
  let wrongLeaf := target 3 0
  let wrongHead := target 2 1
  for t in [source, matched, wrongLeaf, wrongHead] do
    let some (type,_) := infer 0 locals t | throw (IO.userError "ill-typed neutral application")
    unless SpineInference.sameTerm type U do throw (IO.userError "wrong neutral application result type")
  emitEta "eta-neutral-heads" locals source matched U .equal
  emitEta "eta-neutral-heads-reversed" locals matched source U .equal
  noRightRecheck locals source matched
  noRightRecheck locals matched source
  emitEta "eta-neutral-wrong-leaf" locals source wrongLeaf U .different
  emitEta "eta-neutral-wrong-head" locals source wrongHead U .different
  for arg in [reduced,redex] do
    let some (T,_) := infer 0 depLocals (dependentHead arg) | throw (IO.userError "ill-typed dependent head")
    unless SpineInference.sameTerm T (.pi (.app (.var 3) arg) U) do throw (IO.userError "lost dependent head domain")
    let some (result,_) := infer 0 depLocals (dependentApp arg) | throw (IO.userError "ill-typed dependent application")
    unless SpineInference.sameTerm result U do throw (IO.userError "wrong dependent application result")
  emitEta "eta-neutral-dependent" depLocals (dependentApp reduced) (dependentApp redex) U .equal
  noRightRecheck depLocals (dependentApp reduced) (dependentApp redex)

end NeutralApplication

namespace DependentFibers

private abbrev family (k : Kind) : Ctx 2 :=
  .ext (.ext .empty (.univ .strict (.lit 0))) (.pi (.var 0) (.univ k (.lit 0)))
private abbrev proofs (k : Kind) : Ctx 4 := .ext (.ext (family k) (.var 1)) (.var 2)
private abbrev withHead (k : Kind) : Ctx 5 :=
  .ext (proofs k) (.pi (.var 3) (.pi (.app (.var 3) (.var 0)) U))
private abbrev locals (k : Kind) : Ctx 7 :=
  .ext (.ext (withHead k) (.app (.var 3) (.var 2))) (.app (.var 4) (.var 2))
private abbrev left : Tm 7 := .app (.app (.var 2) (.var 4)) (.var 1)
private abbrev right : Tm 7 := .app (.app (.var 2) (.var 3)) (.var 0)

-- Check both the neutral application rule and the public comparison, which
-- can fall back to ordinary conversion. Each operand retains its own type.
private def emit (name : String) (kind : Kind) (want : Bool) : IO Unit := do
  let Γ := locals kind
  unless checkContext 0 Γ do throw (IO.userError "malformed fiber context")
  for (node,expected) in [(left,U),(right,U),(.var 1,.app (.var 5) (.var 4)),(.var 0,.app (.var 5) (.var 3))] do
    let some (actual,_) := infer 0 Γ node | throw (IO.userError "ill-typed fiber input")
    unless SpineInference.sameTerm actual expected do throw (IO.userError "incorrect dependent fiber")
  for (lhs,rhs) in [(left,right),(right,left)] do
    let spine := NeutralConversion.spineCompare 0 32 32 32 32 Γ lhs rhs U 256
    let publicResult := NeutralConversion.publicCompare 0 32 32 32 32 Γ lhs rhs U 256
    unless spine.isSome == want && publicResult.isSome == want do
      throw (IO.userError s!"{name}: wrong dependent comparison")
  IO.println (String.intercalate "\t" [name,"0",String.intercalate "|" (context Γ),term left,term right,term (U : Tm 7),if want then "equal" else "different"])

def observations : IO Unit := do
  emit "cross-fiber-strict" .strict true
  emit "cross-fiber-relevant" .relevant false

-- Close the actual context's domains in their original order. The last
-- binder receives evidence at the left application; the witness returns it.
private def close (binder : {m : Nat} → Tm m → Tm (m+1) → Tm m) :
    {n : Nat} → Ctx n → Tm n → Tm 0
  | _,.empty,t => t
  | _,.ext Γ A,t => close (@binder) Γ (binder A t)

private def wrapper (kind : Kind) (conclusion : Tm 7) : Tm 0 :=
  close (@Tm.pi) (locals kind) (.pi left (wk conclusion))

private def evidence (kind : Kind) : Tm 0 :=
  close (@Tm.lam) (locals kind) (.lam left (.var 0))

private def checkShape (kind : Kind) : IO Unit := do
  let inferred := infer 0 .empty (evidence kind)
  let some (actual,_) := inferred | throw (IO.userError "closed evidence failed inference")
  unless SpineInference.sameTerm actual (wrapper kind left) do throw (IO.userError "wrong source type of evidence")
  unless (asSort (infer 0 .empty (wrapper kind right))).isSome do throw (IO.userError "unformed target statement")

private def checkReceipt (name : String) (kind : Kind) (requested : Tm 7) (want : Receipt) : IO Unit := do
  let request := wrapper kind requested
  let attached := wrapper kind right
  let witness := evidence kind
  projected name request attached witness want
  let result := FunctionEtaCertificate.receive 32 32 32 32 request attached witness 256
  reportCertificate name request attached witness result want

def certificates : IO Unit := do
  checkShape .strict
  checkShape .relevant
  checkReceipt "cert-cross-fiber-strict" .strict right .accepted
  checkReceipt "cert-cross-fiber-relevant" .relevant right (.wrongType (wk right) (wk left))
  checkReceipt "cert-cross-fiber-key" .strict left .changedKey

-- Build the formation derivation for the exact context used in the wire
-- fixture. Each domain is sorted with just its earlier bindings available.
private def formContext : (Δ : Ctx n) → Option (PLift (Declarative.Formed 0 Δ))
  | .empty => some ⟨.empty⟩
  | .ext Δ A => do
    let ⟨prefixOk⟩ ← formContext Δ
    match ok : asSort (infer 0 Δ A) with
    | none => none
    | some (_,_,_) => return ⟨.ext prefixOk (sort_correct
        (ConversionDecision.ordinary_engine_sound 32 0 32 Δ A 256 prefixOk) ok).1⟩

private def checkTrace (Δ : Ctx n) (a b : Tm n)
    (ta : infer 0 Δ a = some (U,256)) (tb : infer 0 Δ b = some (U,256)) : IO Unit := do
  let some ⟨formed⟩ := formContext Δ | throw (IO.userError "strict telescope not formed")
  let some (_,tr) := RecursiveDecision.acceptedTrace formed 32 32 32 a b U 256
    | throw (IO.userError "source comparison returned no strict-fiber trace")
  unless tr.analyze.covered.isNone do throw (IO.userError "expected distinct dependent domains")
  unless !tr.direct && tr.spineTelescope.isSome do
    throw (IO.userError "the two strict arguments must advance the original dependent telescope")
  let typed := ConversionDecision.ordinary_engine_sound 32 0 32
  unless (RecursiveDecision.replayApplications formed 32 32 256 tr
      (typed Δ a 256 formed ta).1 (typed Δ b 256 formed tb).1).isSome do
    throw (IO.userError "application replay did not establish strict-fiber equality")

def checkReplay : IO Unit := do
  checkTrace (locals .strict) left right rfl rfl
  -- Inside the closed witness's last lambda, its evidence binder shifts
  -- both complete applications. This is the actual final type comparison.
  checkTrace (.ext (locals .strict) left) (wk left) (wk right) rfl rfl

end DependentFibers

namespace UnrelatedDomains

-- P and Q are independent telescope entries. Their inhabitants can be
-- checked separately at their declared types, but cannot be interchanged.
private abbrev sorts : Ctx 2 := .ext (.ext .empty (.univ .strict (.lit 0))) U
private abbrev values : Ctx 4 := .ext (.ext sorts (.var 1)) (.var 1)
private abbrev Γ : Ctx 6 := .ext (.ext values (.pi (.var 3) U)) (.pi (.var 3) U)
private abbrev P : Tm 6 := .var 5
private abbrev Q : Tm 6 := .var 4
private abbrev x : Tm 6 := .var 3
private abbrev y : Tm 6 := .var 2
private abbrev fx : Tm 6 := .app (.var 1) x
private abbrev gy : Tm 6 := .app (.var 0) y

private def rejected (name : String) (lhs rhs shared : Tm 6) (leftTyped rightTyped : Bool)
    (diagnostic : String) : IO Unit := do
  let admitted := fun t => (Certificate.checkType 0 32 32 32 Γ t shared 256).isSome
  unless admitted lhs == leftTyped && admitted rhs == rightTyped do throw (IO.userError s!"{name}: wrong operand typing")
  if (NeutralConversion.publicCompare 0 32 32 32 32 Γ lhs rhs shared 256).isSome then
    throw (IO.userError s!"{name}: unexpected public conversion")
  IO.println (String.intercalate "\t" [name,"0",String.intercalate "|" (context Γ),term lhs,term rhs,term shared,diagnostic])

def fixtures : IO Unit := do
  unless checkContext 0 Γ do throw (IO.userError "unformed distinct domains")
  for (t,T) in [(x,P),(y,Q),(fx,U),(gy,U)] do
    let some (got,_) := infer 0 Γ t | throw (IO.userError "untyped operand")
    unless SpineInference.sameTerm got T do throw (IO.userError "wrong declared operand type")
  let mismatchPQ := "ill-typed " ++ term P ++ " " ++ term Q
  let mismatchQP := "ill-typed " ++ term Q ++ " " ++ term P
  rejected "unrelated-direct-strict" x y P true false mismatchPQ
  rejected "unrelated-direct-strict-swapped" y x P false true mismatchPQ
  rejected "unrelated-direct-relevant" y x Q true false mismatchQP
  rejected "unrelated-app-strict-left" fx gy U true true "different"
  rejected "unrelated-app-relevant-left" gy fx U true true "different"

end UnrelatedDomains

namespace ExactTrace
open Omega.FormationTyping.RecursiveDecision

private abbrev g₁ : Ctx 1 := .ext .empty (.univ .strict (.lit 0))
private abbrev g₂ : Ctx 2 := .ext g₁ (.var 0)
private abbrev g₃ : Ctx 3 := .ext g₂ (.var 1)
private abbrev Γ : Ctx 4 := .ext g₃ (.pi (.var 2) (.pi (.var 3) U))
private theorem prefixFormed : Declarative.Formed 0 g₃ := by
  have a : Declarative.Formed 0 g₁ := .ext .empty (.sort trivial)
  have b : Declarative.Formed 0 g₂ := .ext a (.var 0)
  exact .ext b (.var 1)

private theorem formed : Declarative.Formed 0 Γ :=
  .ext prefixFormed (.pi (.var 2) (.pi (.var 3) (.sort trivial)))

private inductive Shape where
  | strict | identical | variable | heads (child : Shape) | app (argument function : Shape)
  | etaLeft (child : Shape) | etaRight (child : Shape) | bothLambda (child : Shape)
  deriving BEq, Repr

private def shape : Trace u Δ a b T → Shape
  | .strict _ => .strict
  | .identical _ => .identical
  | .variable _ => .variable
  | .heads _ _ child => .heads (shape child)
  | .application _ _ argument function => .app (shape argument) (shape function)
  | .etaLeft _ _ child => .etaLeft (shape child)
  | .etaRight _ _ child => .etaRight (shape child)
  | .bothLambda _ _ child => .bothLambda (shape child)

-- h p p and h q q have two distinct strict-argument comparisons, at
-- different application depths. The final function child is the shared h.
def check : IO Unit := do
  let useProof := fun (i : Fin 4) => Tm.app (.app (.var 0) (.var i)) (.var i)
  let some (left,tree) := acceptedTrace formed 32 32 32 (useProof 2) (useProof 1) U 11
    | throw (IO.userError "nested source comparison rejected")
  let expected := Shape.heads (.app .strict (.heads (.app .strict .identical)))
  unless left == 11 && shape tree == expected do throw (IO.userError s!"unexpected nested trace: {repr (shape tree)}, fuel {left}")

-- At the outer application the relevant argument needs beta. Its function
-- child compares strict proofs. Only that one beta contraction accounts for fuel.
private abbrev mixedHead : Ctx 4 := .ext g₃ (.pi (.var 2) (.pi U U))
private abbrev mixed : Ctx 5 := .ext mixedHead U

private theorem mixedFormed : Declarative.Formed 0 mixed := by
  have h : Declarative.Formed 0 mixedHead := .ext prefixFormed (.pi (.var 2) (.pi (.sort trivial) (.sort trivial)))
  exact .ext h (.sort trivial)

def checkMixed : IO Unit := do
  let lhs : Tm 5 := .app (.app (.var 1) (.var 3)) (.app (.lam U (.var 0)) (.var 0))
  let rhs : Tm 5 := .app (.app (.var 1) (.var 2)) (.var 0)
  let some (left,tree) := acceptedTrace mixedFormed 32 32 32 lhs rhs U 11
    | throw (IO.userError "mixed source comparison rejected")
  let expected := Shape.heads (.app (.heads .identical) (.heads (.app .strict .identical)))
  unless left == 10 && shape tree == expected do throw (IO.userError s!"unexpected mixed trace: {repr (shape tree)}, fuel {left}")

end ExactTrace

namespace Specialized
private abbrev familyCtx (k : Kind) : Ctx 2 := .ext (.ext .empty (.univ .strict (.lit 0))) (.pi (.var 0) (.univ k (.lit 0)))
private abbrev proofs (k : Kind) : Ctx 4 := .ext (.ext (familyCtx k) (.var 1)) (.var 2)
private abbrev withH (k : Kind) : Ctx 5 :=
  .ext (proofs k) (.pi (.pi (.var 3) V) (.pi (.var 4) (.app (.var 1) (.var 0))))
private abbrev ctx (k : Kind) : Ctx 7 := .ext (.ext (withH k) (.app (.var 3) (.var 2))) (.app (.var 4) (.var 2))
private abbrev KTy : Tm 7 := .pi (.var 6) V
private abbrev K : Tm 7 := .lam (.var 6) (.pi (.app (.var 6) (.var 0)) U)
private abbrev K' : Tm 7 := .app (.lam KTy (.var 0)) K
private abbrev endTy (which arg : Tm 7) := Tm.app which arg
private abbrev hd (which arg : Tm 7) := Tm.app (.app (.var 2) which) arg
private abbrev lhs : Tm 7 := .app (hd K (.var 4)) (.var 1)
private abbrev rhs : Tm 7 := .app (hd K' (.var 3)) (.var 0)

private theorem formed (k : Kind) : Declarative.Formed 0 (ctx k) := by
  have present : (DependentFibers.formContext (ctx k)).isSome := by cases k <;> rfl
  exact ((DependentFibers.formContext (ctx k)).get present).down

private theorem bothTyped (k : Kind) : Declarative.Derives 0 (ctx k) lhs U ∧ Declarative.Derives 0 (ctx k) rhs U := by
  have left : ∃ fuel, infer 0 (ctx k) lhs = some (U,fuel) := by cases k <;> exact ⟨_,rfl⟩
  have right : ∃ fuel, infer 0 (ctx k) rhs = some (U,fuel) := by cases k <;> exact ⟨_,rfl⟩
  obtain ⟨_,tl⟩ := left
  obtain ⟨_,tr⟩ := right
  exact ⟨(ConversionDecision.ordinary_engine_sound 32 0 32 _ _ _ (formed k) tl).1,
    (ConversionDecision.ordinary_engine_sound 32 0 32 _ _ _ (formed k) tr).1⟩

-- Before weak-head reduction, the two intermediate types are applications
-- K p and ((λ z,z) K) q. Only after specialization do we recover their Pis.
private theorem exposesDomains (k : Kind) :
    (∃ fuel, infer 0 (ctx k) (hd K (.var 4)) = some (endTy K (.var 4),fuel)) ∧
    (∃ fuel, infer 0 (ctx k) (hd K' (.var 3)) = some (endTy K' (.var 3),fuel)) ∧
    Omega.IndexTyping.Head.run 3 (endTy K (.var 4)) [] = some (.pi (.app (.var 5) (.var 4)) U,2) ∧
    Omega.IndexTyping.Head.run 3 (endTy K' (.var 3)) [] = some (.pi (.app (.var 5) (.var 3)) U,1) := by
  cases k <;> exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,rfl,rfl⟩

private def measure (name : String) (kind : Kind) (a b : Tm 7)
    (ta : Declarative.Derives 0 (ctx kind) a U) (tb : Declarative.Derives 0 (ctx kind) b U)
    (equal : Bool) (remaining : Nat) : IO Unit := do
  let Γ := ctx kind
  let wf := formed kind
  unless RecursiveDecision.run 0 32 32 32 Γ a b U 256 == some (equal,remaining) do
    throw (IO.userError s!"{name}: wrong raw decision or remaining fuel")
  match RecursiveDecision.acceptedTrace wf 32 32 32 a b U 256 with
  | none => if equal then throw (IO.userError s!"{name}: lost accepted trace")
  | some (left,tr) =>
    unless equal && left == remaining && tr.analyze.covered.isNone &&
        (RecursiveDecision.replayApplications wf 32 32 256 tr ta tb).isSome do
      throw (IO.userError s!"{name}: specialized telescope did not replay its accepted trace")
  match RecursiveDecision.judgeAt wf 32 32 32 a b U 256 ta tb with
  | .proved left _ => unless equal && left == remaining do throw (IO.userError s!"{name}: unexpected proof")
  | .unequal left _ => unless !equal && left == remaining do throw (IO.userError s!"{name}: unexpected refusal")
  | .missingEvidence => throw (IO.userError s!"{name}: missing evidence")
  IO.println (String.intercalate "\t" [name,"0",String.intercalate "|" (context Γ),term a,term b,term (U : Tm 7),if equal then "equal" else "different"])

def run : IO Unit := do
  let strict := bothTyped .strict
  let relevant := bothTyped .relevant
  measure "eta-specialized-strict" .strict lhs rhs strict.1 strict.2 true 254
  measure "eta-specialized-strict-reverse" .strict rhs lhs strict.2 strict.1 true 253
  measure "eta-specialized-relevant" .relevant lhs rhs relevant.1 relevant.2 false 255
  measure "eta-specialized-relevant-reverse" .relevant rhs lhs relevant.2 relevant.1 false 254
private def receipt (name : String) (k : Kind) (want : Receipt) : IO Unit := do
  let witness := DependentFibers.close (@Tm.lam) (ctx k) (.lam lhs (.var 0))
  let direct := DependentFibers.close (@Tm.pi) (ctx k) (.pi lhs (wk lhs))
  let goal := DependentFibers.close (@Tm.pi) (ctx k) (.pi lhs (wk rhs))
  let inferred := infer 0 .empty witness
  unless (inferred.map (fun p => SpineInference.sameTerm p.1 direct)) == some true &&
      (asSort (infer 0 .empty goal)).isSome do throw (IO.userError s!"{name}: malformed closed telescope")
  let verdict := FunctionEtaCertificate.receiveWith .projected 32 32 32 32 goal goal witness 256
  reportCertificate name goal goal witness verdict want

def certificates : IO Unit := do
  receipt "cert-specialized-strict" .strict .accepted
  receipt "cert-specialized-relevant" .relevant (.wrongType (wk rhs) (wk lhs))

end Specialized

namespace ProjectedEta
private abbrev familyFn : Tm n := .pi U (.pi (.var 0) (.var 1))
private abbrev g₁ : Ctx 1 := .ext .empty U
private abbrev g₂ : Ctx 2 := .ext g₁ familyFn
private abbrev g₃ : Ctx 3 := .ext g₂ familyFn
private abbrev Γ : Ctx 4 := .ext g₃ (.pi U (.pi (.pi (.var 0) (.var 1)) U))
private abbrev hx : Tm 4 := .app (.var 0) (.var 3)
private abbrev result : Tm 4 := .app (.var 2) (.var 3)
private abbrev expandResult (idx : Fin 5) : Tm 4 :=
  .lam (.var 3) (.app (.app (.var idx) (.var 4)) (.var 0))
private abbrev plain : Tm 4 := .app hx result
private abbrev wrapped : Tm 4 := .app hx (expandResult 3)
private abbrev other : Tm 4 := .app hx (expandResult 2)
-- Requiring the precise trace distinguishes absence of a source decision
-- from completed inequality, and pins which lambda supplied the first body.
private def traceCase (name : String) (Δ : Ctx n) (a b T : Tm n)
    (want : Option ExactTrace.Shape) : IO Unit := do
  let some ⟨formed⟩ := DependentFibers.formContext Δ | throw (IO.userError s!"{name}: bad context")
  let typed := fun (t : Tm n) => do
    match q : Certificate.checkType 0 32 32 32 Δ t T 256 with
    | none => none
    | some left => return PLift.up (Certificate.check_sound 0 32 32 32 Δ t T 256 left formed q).1
  let some ⟨ta⟩ := typed a | throw (IO.userError s!"{name}: ill-typed left")
  let some ⟨tb⟩ := typed b | throw (IO.userError s!"{name}: ill-typed right")
  let some (equal,remaining) := RecursiveDecision.run 0 32 32 32 Δ a b T 256
    | throw (IO.userError s!"{name}: no projected decision")
  unless equal == want.isSome do throw (IO.userError s!"{name}: wrong projected decision")
  match RecursiveDecision.judgeAt formed 32 32 32 a b T 256 ta tb with
  | .proved last _ => unless equal && last == remaining do throw (IO.userError s!"{name}: wrong projected proof")
  | .unequal last _ => unless !equal && last == remaining do throw (IO.userError s!"{name}: wrong projected refusal")
  | .missingEvidence => throw (IO.userError s!"{name}: missing projected evidence")
  match RecursiveDecision.acceptedTrace formed 32 32 32 a b T 256,want with
  | some (left,tr),some tree =>
    unless left == remaining && ExactTrace.shape tr == tree do
      throw (IO.userError s!"{name}: unexpected eta trace {repr (ExactTrace.shape tr)} with fuel {left}")
  | none,none => pure ()
  | _,_ => throw (IO.userError s!"{name}: wrong accepted trace")

private abbrev leaf := ExactTrace.Shape.identical
private abbrev exposed (s : ExactTrace.Shape) := ExactTrace.Shape.heads s
private abbrev etaLeft (s : ExactTrace.Shape) := exposed (.etaLeft s)
private abbrev etaRight (s : ExactTrace.Shape) := exposed (.etaRight s)
private abbrev both (s : ExactTrace.Shape) := exposed (.bothLambda s)

def check : IO Unit := do
  let f : Tm 2 := .var 1
  let oneLambda : Tm 2 := .lam V (.app (.var 2) (.var 0))
  traceCase "eta-left" functions (expanded 3) f dependentFn (some (etaLeft (etaLeft leaf)))
  traceCase "eta-right" functions f (expanded 3) dependentFn (some (etaRight (etaLeft leaf)))
  traceCase "eta-other-left" functions (expanded 2) f dependentFn none
  traceCase "eta-other-right" functions f (expanded 2) dependentFn none
  traceCase "eta-under-lambda" functions oneLambda (expanded 3) dependentFn (some (both (etaRight leaf)))
  traceCase "eta-both-reversed" functions (expanded 3) oneLambda dependentFn (some (both (etaLeft leaf)))
  emitEta "eta-both-reversed" functions (expanded 3) oneLambda dependentFn .equal
  let expected := fun (arg : ExactTrace.Shape) => some (exposed (.app arg leaf))
  traceCase "eta-result-nested" Γ plain wrapped U (expected (etaRight leaf))
  traceCase "eta-result-nested-reverse" Γ wrapped plain U (expected (etaLeft leaf))
  traceCase "eta-result-wrong-function" Γ plain other U none
  emitEta "eta-result-nested" Γ plain wrapped U .equal
  emitEta "eta-result-nested-reverse" Γ wrapped plain U .equal
  emitEta "eta-result-wrong-function" Γ plain other U .different

private def nestedReceipt (name : String) (goal : Tm 4) (want : Receipt) : IO Unit := do
  let request := DependentFibers.close (@Tm.pi) Γ (.pi plain (wk goal))
  let witness := DependentFibers.close (@Tm.lam) Γ (.lam plain (.var 0))
  unless (asSort (infer 0 .empty request)).isSome do throw (IO.userError s!"{name}: unformed statement")
  let decision := FunctionEtaCertificate.receiveWith .projected 32 32 32 32 request request witness 256
  reportCertificate name request request witness decision want

def certificates : IO Unit := do
  nestedReceipt "cert-eta-result-nested" wrapped .accepted
  nestedReceipt "cert-eta-result-wrong-function" other (.wrongType (wk other) (wk plain))

-- Under z : G p, the left body uses z, whereas the right body retains
-- y : G q. Opening the binder must preserve both of these operand types.
private abbrev domain : Tm 7 := .app (.var 5) (.var 4)
private abbrev bodyLeft : Tm 8 := .app (.app (.var 3) (.var 5)) (.var 0)
private abbrev lambdaLeft : Tm 7 := .lam domain bodyLeft
private abbrev lambdaRight : Tm 7 := .lam domain (wk DependentFibers.right)
private abbrev atBinder : Tm 7 := .pi domain U

private def needsBodyReplay : RecursiveDecision.Trace u Δ a b T → Bool
  | .heads _ _ child => needsBodyReplay child
  | .bothLambda _ _ body => body.analyze.covered.isNone
  | _ => false

private def binderResult (name : String) (k : Kind) (a b : Tm 7) (equal : Bool) : IO Unit := do
  let Δ := DependentFibers.locals k
  let some ⟨formed⟩ := DependentFibers.formContext Δ | throw (IO.userError s!"{name}: bad context")
  let derivation := fun (t : Tm 7) => do
    match ok : Certificate.checkType 0 32 32 32 Δ t atBinder 256 with
    | none => none
    | some left => return PLift.up (Certificate.check_sound 0 32 32 32 Δ t atBinder 256 left formed ok).1
  let some ⟨ta⟩ := derivation a | throw (IO.userError s!"{name}: ill-typed left")
  let some ⟨tb⟩ := derivation b | throw (IO.userError s!"{name}: ill-typed right")
  match RecursiveDecision.acceptedTrace formed 32 32 32 a b atBinder 256 with
  | some (_,tree) =>
    unless equal && needsBodyReplay tree && tree.analyze.covered.isNone &&
        !tree.direct && tree.spineTelescope.isNone && tree.composed &&
        (RecursiveDecision.replayApplications formed 32 32 256 tree ta tb).isSome do
      throw (IO.userError s!"{name}: missing replay under the lambda")
  | none => if equal then throw (IO.userError s!"{name}: missing strict trace")
  match RecursiveDecision.judgeAt formed 32 32 32 a b atBinder 256 ta tb with
  | .proved _ _ => unless equal do throw (IO.userError s!"{name}: unexpected equality")
  | .unequal _ _ => if equal then throw (IO.userError s!"{name}: unexpected inequality")
  | .missingEvidence => throw (IO.userError s!"{name}: unfinished projected judgment")
  IO.println (String.intercalate "\t" [name,"0",String.intercalate "|" (context Δ),term a,term b,term (atBinder : Tm 7),if equal then "equal" else "different"])

def binderCases : IO Unit := do
  binderResult "eta-fiber-bodies-strict" .strict lambdaLeft lambdaRight true
  binderResult "eta-fiber-bodies-strict-reverse" .strict lambdaRight lambdaLeft true
  binderResult "eta-fiber-bodies-relevant" .relevant lambdaLeft lambdaRight false
  binderResult "eta-fiber-bodies-relevant-reverse" .relevant lambdaRight lambdaLeft false

end ProjectedEta

private def checkEtaAtRelatedDomains (Γ : Ctx n) (formed : Declarative.Formed 0 Γ)
    (name : String) (a b : Tm n) (equal : Bool) : IO Unit := do
  let getTyped := fun (t : Tm n) => do
    match obs : infer 0 Γ t with
    | none => none
    | some (T,_) =>
      if eq : SpineInference.sameTerm T U then
        let typed := (ConversionDecision.ordinary_engine_sound 32 0 32 Γ t 256 formed obs).1
        some (PLift.up (show Declarative.Derives 0 Γ t U from (SpineInference.term_equal _ _).mp eq ▸ typed))
      else none
  let some ⟨ta⟩ := getTyped a | throw (IO.userError "ill-typed left")
  let some ⟨tb⟩ := getTyped b | throw (IO.userError "ill-typed right")
  unless RecursiveDecision.run 0 32 32 32 Γ a b U 256 == some (equal,256) do
    throw (IO.userError s!"{name}: wrong raw result")
  match RecursiveDecision.acceptedTrace formed 32 32 32 a b U 256 with
  | some (left,tr) =>
    unless equal && left == 256 && tr.analyze.covered.isNone &&
        (RecursiveDecision.replayApplications formed 32 32 256 tr ta tb).isSome do
      throw (IO.userError s!"{name}: failed eta replay across related types")
  | none => if equal then throw (IO.userError s!"{name}: missing accepted trace")
  match RecursiveDecision.judgeAt formed 32 32 32 a b U 256 ta tb with
  | .proved left _ => unless equal && left == 256 do throw (IO.userError s!"{name}: unexpected proof")
  | .unequal left _ => unless !equal && left == 256 do throw (IO.userError s!"{name}: unexpected refusal")
  | .missingEvidence => throw (IO.userError s!"{name}: missing heterogeneous eta evidence")
  IO.println (String.intercalate "\t" [name,"0",String.intercalate "|" (context Γ),term a,term b,term (U : Tm n),if equal then "equal" else "different"])

private def relatedDomainReceipt (Γ : Ctx n) (name : String) (a b : Tm n) (want : Receipt) : IO Unit := do
  let request := DependentFibers.close (@Tm.pi) Γ (.pi a (wk b))
  let witness := DependentFibers.close (@Tm.lam) Γ (.lam a (.var 0))
  let direct := DependentFibers.close (@Tm.pi) Γ (.pi a (wk a))
  unless ((infer 0 .empty witness).map (fun v => SpineInference.sameTerm v.1 direct)) == some true &&
      (asSort (infer 0 .empty request)).isSome do throw (IO.userError s!"{name}: ill-formed closed terms")
  let verdict := FunctionEtaCertificate.receiveWith .projected 32 32 32 32 request request witness 256
  reportCertificate name request request witness verdict want

namespace DifferentEtaDomains

private abbrev g₁ : Ctx 1 := .ext .empty (.univ .strict (.lit 0))
private abbrev g₃ : Ctx 3 := .ext (.ext g₁ (.var 0)) (.var 1)
private abbrev g₅ : Ctx 5 := .ext (.ext g₃ U) (.pi (.var 3) U)
-- The written domain in the second pair mentions the proof and reduces to Z.
private abbrev domain (reduce : Bool) (P Z r : Tm n) : Tm n :=
  if reduce then .app (.lam P (wk Z)) r else Z
private abbrev kType (reduce : Bool) : Tm 5 :=
  .pi (.var 4) (.pi (domain reduce (.var 5) (.var 2) (.var 0)) (.app (.var 2) (.var 1)))
private abbrev g₇ (reduce : Bool) : Ctx 7 := .ext (.ext g₅ (kType reduce)) (wk (kType reduce))
private abbrev hType (reduce : Bool) : Tm 7 :=
  .pi (.var 6) (.pi (.pi (domain reduce (.var 7) (.var 4) (.var 0)) (.app (.var 4) (.var 1))) U)
private abbrev locals (reduce : Bool) : Ctx 8 := .ext (g₇ reduce) (hType reduce)
private abbrev leftArg (reduce : Bool) : Tm 8 :=
  .lam (domain reduce (.var 7) (.var 4) (.var 6)) (.app (.app (.var 3) (.var 7)) (.var 0))
private abbrev rightArg (fn : Fin 8) : Tm 8 := .app (.var fn) (.var 5)
private abbrev lhs (reduce : Bool) : Tm 8 := .app (.app (.var 0) (.var 6)) (leftArg reduce)
private abbrev rhs (fn : Fin 8) : Tm 8 := .app (.app (.var 0) (.var 5)) (rightArg fn)
private abbrev arrow (reduce : Bool) (idx : Fin 8) : Tm 8 :=
  .pi (domain reduce (.var 7) (.var 4) (.var idx)) (wk (.app (.var 3) (.var idx)))
private theorem formed (reduce : Bool) : Declarative.Formed 0 (locals reduce) := by
  cases reduce <;> exact ((DependentFibers.formContext _).get (by rfl)).down

-- The inferred arrows retain the written domain and the relevant family index.
private theorem argumentTypes (reduce : Bool) :
    (infer 0 (locals reduce) (leftArg reduce)).map Prod.fst = some (arrow reduce 6) ∧
    (infer 0 (locals reduce) (rightArg 2)).map Prod.fst = some (arrow reduce 5) ∧
    (infer 0 (locals reduce) (rightArg 1)).map Prod.fst = some (arrow reduce 5) := by
  cases reduce <;> exact ⟨rfl,rfl,rfl⟩

def run : IO Unit := do
  checkEtaAtRelatedDomains (locals false) (formed false) "eta-distinct-domains" (lhs false) (rhs 2) true
  checkEtaAtRelatedDomains (locals false) (formed false) "eta-distinct-domains-reverse" (rhs 2) (lhs false) true
  checkEtaAtRelatedDomains (locals false) (formed false) "eta-distinct-domains-other" (lhs false) (rhs 1) false
  checkEtaAtRelatedDomains (locals false) (formed false) "eta-distinct-domains-other-reverse" (rhs 1) (lhs false) false
  relatedDomainReceipt (locals false) "cert-distinct-eta" (lhs false) (rhs 2) .accepted
  relatedDomainReceipt (locals false) "cert-distinct-eta-other" (lhs false) (rhs 1) (.wrongType (wk (rhs 1)) (wk (lhs false)))
  checkEtaAtRelatedDomains (locals true) (formed true) "eta-beta-domains" (lhs true) (rhs 2) true
  checkEtaAtRelatedDomains (locals true) (formed true) "eta-beta-domains-reverse" (rhs 2) (lhs true) true
end DifferentEtaDomains

namespace StrictEtaDomains

private abbrev g₁ (p : Kind) : Ctx 1 := .ext .empty (.univ p (.lit 0))
private abbrev g₃ (p : Kind) : Ctx 3 := .ext (.ext (g₁ p) (.var 0)) (.var 1)
private abbrev g₄ (p g : Kind) : Ctx 4 := .ext (g₃ p) (.pi (.var 2) (.univ g (.lit 0)))
private abbrev kType : Tm 4 := .pi (.var 3) (.pi (.app (.var 1) (.var 0)) U)
private abbrev g₆ (p g : Kind) : Ctx 6 := .ext (.ext (g₄ p g) kType) (wk kType)
private abbrev hType : Tm 6 := .pi (.var 5) (.pi (.pi (.app (.var 3) (.var 0)) U) U)
private abbrev Γ (p g : Kind) : Ctx 7 := .ext (g₆ p g) hType
private abbrev fiber (idx : Fin 7) : Tm 7 := .app (.var 3) (.var idx)
private abbrev leftArg : Tm 7 := .lam (fiber 5) (.app (.app (.var 3) (.var 6)) (.var 0))
private abbrev rightArg (fn : Fin 7) : Tm 7 := .app (.var fn) (.var 4)
private abbrev lhs : Tm 7 := .app (.app (.var 0) (.var 5)) leftArg
private abbrev rhs (fn : Fin 7) : Tm 7 := .app (.app (.var 0) (.var 4)) (rightArg fn)
private abbrev arrow (idx : Fin 7) : Tm 7 := .pi (fiber idx) U
private theorem formed (p g : Kind) : Declarative.Formed 0 (Γ p g) := by
  cases p <;> cases g <;> exact ((DependentFibers.formContext _).get (by rfl)).down

-- The inferred domains preserve the two proof indices for every choice
-- of the input sort and the family's result sort.
private theorem argumentTypes (p g : Kind) :
    (infer 0 (Γ p g) leftArg).map Prod.fst = some (arrow 5) ∧
    (infer 0 (Γ p g) (rightArg 2)).map Prod.fst = some (arrow 4) ∧
    (infer 0 (Γ p g) (rightArg 1)).map Prod.fst = some (arrow 4) := by
  cases p <;> cases g <;> exact ⟨rfl,rfl,rfl⟩

private def checkFamily (p g : Kind) (label : String) (want : Bool) : IO Unit := do
  let targets := Γ p g
  let root := RecursiveDecision.run 0 32 32 32 targets (fiber 5) (fiber 4) (.univ g (.lit 0)) 256
  unless root == some (want,256) do throw (IO.userError s!"{label}: wrong result for the two inferred domains")
  -- Each full eta calculation observes the exact same fresh variable on both
  -- sides. The two applications of h and k must still compare p with q.
  if let .relevant := g then
    let index : ExactTrace.Shape := .heads (.app .strict .identical)
    let body : ExactTrace.Shape := .heads (.app .identical index)
    for (a,b,shape) in [(lhs,rhs 2,ExactTrace.Shape.etaLeft body),
                         (rhs 2,lhs,ExactTrace.Shape.etaRight body)] do
      let some (last,tr) := RecursiveDecision.acceptedTrace (formed p g) 32 32 32 a b U 256
        | throw (IO.userError s!"{label}: missing eta trace")
      unless last == 256 && ExactTrace.shape tr == .heads (.app (.heads shape) index) do
        throw (IO.userError s!"{label}: expected structural equality for the fresh variable")
  checkEtaAtRelatedDomains targets (formed p g) ("eta-" ++ label) lhs (rhs 2) want
  checkEtaAtRelatedDomains targets (formed p g) ("eta-" ++ label ++ "-reverse") (rhs 2) lhs want
  relatedDomainReceipt targets ("cert-" ++ label) lhs (rhs 2)
    (if want then .accepted else .wrongType (wk (rhs 2)) (wk lhs))

def run : IO Unit := do
  let rows := Γ .strict .strict
  let ctx := formed .strict .strict
  checkEtaAtRelatedDomains rows ctx "eta-strict-native-domain" lhs (rhs 2) true
  checkEtaAtRelatedDomains rows ctx "eta-strict-native-domain-reverse" (rhs 2) lhs true
  checkEtaAtRelatedDomains rows ctx "eta-strict-native-domain-other" lhs (rhs 1) false
  checkEtaAtRelatedDomains rows ctx "eta-strict-native-domain-other-reverse" (rhs 1) lhs false
  relatedDomainReceipt rows "cert-strict-native-domain" lhs (rhs 2) .accepted
  relatedDomainReceipt rows "cert-strict-native-domain-other" lhs (rhs 1) (.wrongType (wk (rhs 1)) (wk lhs))
  checkFamily .strict .relevant "strict-input-relevant-fibers" true
  checkFamily .relevant .strict "relevant-input-strict-fibers" false
end StrictEtaDomains

namespace DualFibers

private abbrev g₁ : Ctx 1 := .ext .empty (.univ .strict (.lit 0))
private abbrev g₃ : Ctx 3 := .ext (.ext g₁ (.var 0)) (.var 1)
private abbrev g₄ : Ctx 4 := .ext g₃ (.pi (.var 2) (.univ .strict (.lit 0)))
private abbrev g₅ : Ctx 5 := .ext g₄ (.pi (.var 3) U)
private abbrev kType : Tm 5 := .pi (.var 4) (.pi (.app (.var 2) (.var 0)) (.app (.var 2) (.var 1)))
private abbrev g₇ : Ctx 7 := .ext (.ext g₅ kType) (wk kType)
private abbrev hType : Tm 7 := .pi (.var 6) (.pi (.pi (.app (.var 4) (.var 0)) (.app (.var 4) (.var 1))) U)
private abbrev Γ : Ctx 8 := .ext g₇ hType
private abbrev fiber (idx : Fin 8) : Tm 8 := .app (.var 4) (.var idx)
private abbrev output (idx : Fin 8) : Tm 8 := .app (.var 3) (.var idx)
private abbrev leftArg : Tm 8 := .lam (fiber 6) (.app (.app (.var 3) (.var 7)) (.var 0))
private abbrev rightArg (fn : Fin 8) : Tm 8 := .app (.var fn) (.var 5)
private abbrev lhs : Tm 8 := .app (.app (.var 0) (.var 6)) leftArg
private abbrev rhs (fn : Fin 8) : Tm 8 := .app (.app (.var 0) (.var 5)) (rightArg fn)
private abbrev arrow (idx : Fin 8) : Tm 8 := .pi (fiber idx) (wk (output idx))
private theorem formed : Declarative.Formed 0 Γ :=
  ((DependentFibers.formContext Γ).get (by rfl)).down


-- The index appears in both halves of each independently inferred arrow.
private theorem functionArgumentTypes :
    (infer 0 Γ leftArg).map Prod.fst = some (arrow 6) ∧
    (infer 0 Γ (rightArg 2)).map Prod.fst = some (arrow 5) ∧
    (infer 0 Γ (rightArg 1)).map Prod.fst = some (arrow 5) := ⟨rfl,rfl,rfl⟩

def run : IO Unit := do
  checkEtaAtRelatedDomains Γ formed "eta-dual-fiber" lhs (rhs 2) true
  checkEtaAtRelatedDomains Γ formed "eta-dual-fiber-reverse" (rhs 2) lhs true
  checkEtaAtRelatedDomains Γ formed "eta-dual-fiber-other" lhs (rhs 1) false
  checkEtaAtRelatedDomains Γ formed "eta-dual-fiber-other-reverse" (rhs 1) lhs false
  relatedDomainReceipt Γ "cert-eta-dual-fiber" lhs (rhs 2) .accepted
  relatedDomainReceipt Γ "cert-eta-dual-fiber-reverse" (rhs 2) lhs .accepted
  relatedDomainReceipt Γ "cert-eta-dual-fiber-other" lhs (rhs 1) (.wrongType (wk (rhs 1)) (wk lhs))
end DualFibers


end Omega.FormationComparison

#eval Omega.FormationComparison.fixtures

#eval Omega.FormationComparison.certificates

#eval Omega.FormationComparison.eta

#eval Omega.FormationComparison.etaCertificates

#eval Omega.FormationComparison.StrictFamily.certificates

#eval Omega.FormationComparison.NeutralApplication.fixtures

#eval Omega.FormationComparison.DependentFibers.observations

#eval Omega.FormationComparison.DependentFibers.certificates

#eval Omega.FormationComparison.UnrelatedDomains.fixtures

#eval Omega.FormationComparison.ExactTrace.check

#eval Omega.FormationComparison.ExactTrace.checkMixed

#eval Omega.FormationComparison.DependentFibers.checkReplay

#eval Omega.FormationComparison.Specialized.run

#eval Omega.FormationComparison.Specialized.certificates

#eval Omega.FormationComparison.ProjectedEta.check

#eval Omega.FormationComparison.ProjectedEta.certificates

#eval Omega.FormationComparison.ProjectedEta.binderCases

#eval Omega.FormationComparison.DifferentEtaDomains.run

#eval Omega.FormationComparison.StrictEtaDomains.run

#eval Omega.FormationComparison.DualFibers.run

#eval Omega.DependentPairs.Examples.observations
