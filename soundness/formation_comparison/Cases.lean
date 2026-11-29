import FunctionCertificate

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

private def emitCertificate (name : String) (request attached witness : Tm 0) (want : Receipt) : IO Unit := do
  let decision := Certificate.receive 32 32 32 request attached witness 256
  let observed ← match decision, want with
    | some _, .accepted => pure "accepted"
    | none, .changedKey => pure "carrier"
    | none, .wrongType ex ac => pure ("type " ++ term ex ++ " " ++ term ac)
    | none, .wrongArgument ex ac => pure ("argument " ++ term ex ++ " " ++ term ac)
    | _,_ => throw (IO.userError s!"{name}: wrong certificate decision")
  IO.println (String.intercalate "\t" [name,term request,term attached,term witness,observed])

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

end Omega.FormationComparison

#eval Omega.FormationComparison.fixtures

#eval Omega.FormationComparison.certificates
