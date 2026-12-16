import PsiReceiver

open Omega.Synchronization.Compiler

-- Keep the byte comparisons independent of the source and catalog guards.
-- A failure here cannot be hidden by an earlier manifest rejection.
def main : IO Unit := do
  let lock := ByteArray.mk #[1,2,3]
  let pin := SourceDigest.digest lock
  let identity := ByteArray.mk (Array.replicate 66 (0 : UInt8))
  let other := identity.set! 65 1
  let image := ByteArray.mk #[2,3]
  let dispatch := ByteArray.mk #[4,5]
  let vm := ByteArray.mk #[6,7]
  let direct : Receiver.Snapshot := ⟨image, identity, dispatch, vm⟩
  let receipt := identity ++ pin
  unless Receiver.check direct direct lock pin receipt do
    throw (IO.userError "Matching receiver evidence failed")
  for changed in [{direct with image := image.push 0}, {direct with identity := other},
      {direct with dispatch := vm}, {direct with vm := dispatch}] do
    if Receiver.check direct changed lock pin (changed.identity ++ pin) then
      throw (IO.userError "Changed installation passed with a matching receipt")
  let shorter := identity.extract 0 65
  let malformed := {direct with identity := shorter}
  if Receiver.check malformed malformed lock pin (shorter ++ pin) then
    throw (IO.userError "Short identities agreed")
  let wrong := SourceDigest.digest (lock.push 0)
  let accepts := Receiver.check direct direct
  if accepts lock pin .empty || accepts lock pin (other ++ pin) ||
      accepts lock pin (receipt.push 0) || accepts lock pin (identity ++ wrong) ||
      accepts lock pin (pin ++ identity) || accepts (lock.push 0) pin receipt ||
      accepts lock wrong (identity ++ wrong) then
    throw (IO.userError "Changed receiver lock, approval or receipt passed")
  IO.println "Receiver controls refused 12 changes to snapshots, authorization and receipts."
