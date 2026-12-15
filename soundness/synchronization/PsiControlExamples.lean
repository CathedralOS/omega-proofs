import PsiCompatibilityCheck

-- Exercise graph composition in memory. No command-line arguments, images,
-- executable credentials or positive control receipts enter these examples.
namespace ControlExamples

private def check (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError s!"Graph comparison failed: {label}")

private def providers : IO Unit := do
  let rows := "psisync-v6.1 report rows=11 obligations=2 first_row=4 first_tag=38 layout=1:0:2,2:7,3:9 slots=7:0,8:0 offers=7:3,7:2 map=0000002600260000000000"
  let first := "psisync-v6.4 dispatch entry=1 graph=1:0:2:3,2:7,3:9 bindings=7:0:2:3,8:0:4:0 pairs=00000000000026020000260400000000000000000000"
  let code := "psi control-v1 1:5:0/5,c:2,l,q:2:6:3:7/6,b:7,u/7,b:8,u;2:1:0/1,l,r;3:1:0/1,l,u"
  let vm := "psi vm-v1 1:5/c:1,l,q:2:6:1:3:7:2/g,u/g,u;2:1/l,r;3:1/l,u"
  let same := first.replace "7:0:2:3,8:0:4:0" "8:0:4:0,7:0:2:3"
  let other := (first.replace "1:0:2:3" "1:0:2:2").replace "7:0:2:3" "7:0:2:2"
  check (modelAgreement rows first first code vm 1) "base graph"
  check (modelAgreement rows first same code vm 1) "reordered bindings"
  check (modelAgreement rows other other code vm 1) "alternative provider"
  check (!modelAgreement rows first other code vm 1) "changed provider"
  for (published, lowered) in [
    (code.replace "c:2" "c:3", vm.replace "c:1" "c:2"),
    (code.replace "b:7" "b:8", vm),
    (code, vm.replace "c:1" "l"),
    (code, vm.replace "c:1" "c:2"),
    (code, vm.replace "q:2:6:1:3:7:2" "q:3:7:2:2:6:1"),
    (code, vm.replace "3:7:2" "3:7:1"),
    (code, vm.replace "g,u" "l,u"),
    (code, vm.replace "l,r" "l,u")] do
    check (!modelAgreement rows first first published lowered 1) "changed control"

private def dormant : IO Unit := do
  let rows := "psisync-v6.1 report rows=3 obligations=1 first_row=2 first_tag=38 layout=1:0,2:1 slots=7:0 map=002600"
  let first := "psisync-v6.4 dispatch entry=1 graph=1:0,2:1 bindings=7:0:253:0 pairs=000026fd0000"
  let code := "psi control-v1 1:1:0/1,u;2:1:0/1,b:7,u"
  let vm := "psi vm-v1 1:1/u;2:1/g,u"
  let changed := first.replace "entry=1" "entry=2"
  let missing := (first.replace ":253:" ":250:").replace "26fd" "26fa"
  check (modelAgreement rows first first code vm 1) "dormant"
  check (!modelAgreement rows changed changed code vm 2) "active"
  check (!modelAgreement rows missing missing code vm 1) "wrong fact"
  check (!modelAgreement rows first first code (vm.replace "g,u" "l,u") 1) "removed slot"
  let rows := "psisync-v6.1 report rows=6 obligations=1 first_row=5 first_tag=38 layout=1:0:2,2:2:3,3:4 slots=7:0 map=000000002600"
  let first := "psisync-v6.4 dispatch entry=1 graph=1:0:2,2:2:3,3:4 bindings=7:0:253:0 pairs=000000000000000026fd0000"
  let code := "psi control-v1 1:1:0/1,c:2,u;2:1:0/1,c:3,u;3:1:0/1,b:7,u"
  let vm := "psi vm-v1 1:1/c:1,u;2:1/c:2,u;3:1/g,u"
  let bound := (first.replace ":253:" ":4:").replace "26fd" "2604"
  check (!modelAgreement rows first first code vm 1) "unbound transitive call"
  check (modelAgreement rows bound bound code vm 1) "bound transitive call"

#eval providers
#eval dormant

end ControlExamples
