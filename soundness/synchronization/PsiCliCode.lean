import PsiCliProduct
import PsiSiteWire

namespace Omega.Synchronization.Compiler.CliCode
open ExitWire SiteWire

-- CpuSupports reads the invocation's immutable CPU feature set. This is a
-- scalar predicate, not a provider or a transfer. Only the Linux x86-64
-- executable is reviewed here. Keep the historical site reader unchanged.
def operation : Read Control.Site := do
  let c ← get
  if let some b := c.bytes[c.pos]? then
    if b == 142 then
      tag 142
      need ([3,14,15,22,24,86,156,157].contains (← byte)) "unsupported packed binary"
      argument; argument
      return .localOp
    if b == 143 then
      tag 143
      let op ← byte
      if op == 24 then
        need ((← byte) < 16) "packed shift count"
      else
        need ([19,57,58,62,63].contains op) "unsupported packed unary"
      argument
      return .localOp
    if b == 159 then
      tag 159; x86Feature
      return .localOp
    if [33,34,39,41,50].contains b.toNat then
      tag b.toNat
      return ← directCall b.toNat true
  operationKind

def machine := SiteWire.machineWith operation true true

structure Program where
  code : List Control.Description
  candidates : List ServiceWire.Candidate

def Program.offers (p : Program) : Hosted.Link.Offers :=
  p.candidates.map fun c => (c.boundary,c.machine)

-- Fixed cuts belong only to CliProduct.review .hosted, which checks the
-- semantic digest and publication manifest. No offset comes from an
-- inspector, retained launch, provider proposal or caller.
def read (spans : Identities) : Read Program := do
  let expected ← behaviors
  need (expected.size == CliProduct.Layout.hosted.machineCount) "CLI behavior count"
  let rows ← candidatesFor true spans
  need (rows.length == 416) "CLI provider candidates"
  machineTablesWith true true
  need ((← count) == expected.size) "CLI machine count"
  let mut code := []
  for i in [0:expected.size] do
    let (m,sites) ← machine (i+1)
    let some row := expected[i]? | throw "missing CLI behavior"
    need (decide (row = sites)) s!"CLI invocation mismatch in {i+1}"
    code := m :: code
  need ((← get).pos == (← get).limit) "CLI machine extent"
  return ⟨code.reverse,rows⟩

def decode (pub : ByteArray) : Except String Program := do
  let some spans := CliProduct.names? .hosted pub | throw "unexpected CLI header"
  read spans |>.run' ⟨pub,37909545,95165337,spans.size⟩

end Omega.Synchronization.Compiler.CliCode
