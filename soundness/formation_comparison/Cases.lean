import FunctionCertificate
import FunctionEta
import FunctionEtaCertificate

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

private def reportCertificate (name : String) (request attached witness : Tm 0)
    (decision : Option Nat) (want : Receipt) : IO Unit := do
  let observed ← match decision, want with
    | some _, .accepted => pure "accepted"
    | none, .changedKey => pure "carrier"
    | none, .wrongType ex ac => pure ("type " ++ term ex ++ " " ++ term ac)
    | none, .wrongArgument ex ac => pure ("argument " ++ term ex ++ " " ++ term ac)
    | _,_ => throw (IO.userError s!"{name}: wrong certificate decision")
  IO.println (String.intercalate "\t" [name,term request,term attached,term witness,observed])

private def emitCertificate (name : String) (request attached witness : Tm 0) (want : Receipt) : IO Unit :=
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

private def etaCertificate (name : String) (request attached : Tm 0) (want : Receipt) : IO Unit :=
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

private def emitStrict (name : String) (request attached witness : Tm 0) (want : Receipt) : IO Unit :=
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

end Omega.FormationComparison

#eval Omega.FormationComparison.fixtures

#eval Omega.FormationComparison.certificates

#eval Omega.FormationComparison.eta

#eval Omega.FormationComparison.etaCertificates

#eval Omega.FormationComparison.StrictFamily.certificates
