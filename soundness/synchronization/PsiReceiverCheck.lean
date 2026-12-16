import PsiReceiver
import PsiCallbackReview

open Omega.Synchronization.Compiler

open Omega.Synchronization.Compiler.CallbackReview

-- Include an admitted registration and a nested policy call. Otherwise a
-- checker that refused all nonempty inventories would pass every mutation.
private def reviewExample : IO Unit := do
  let slot : Slot := ⟨3,1,0⟩
  let b : Binder := ⟨slot,"entry",false⟩
  let decl : Declaration := ⟨"entry","service",[1]⟩
  let a : Application := ⟨slot,5,decl,4,true⟩
  let m : Inventory :=
    ⟨none,[b],fun i => if i == 5 then some decl else none,[4],[⟨5,4⟩],[a]⟩
  let machine := fun i => if i == 1 then some [Op.direct 2] else some [Op.localStep]
  let p : Policy := ⟨[1],[1,2],machine,m⟩
  unless review m && closed p do throw (IO.userError "Valid isolated policy refused")
  for changed in [{m with entry := some 1}, {m with binders := []},
      {m with binders := [{b with synchronous := true}]}, {m with applications := []},
      {m with applications := [a,a]}, {m with candidates := [⟨6,4⟩]},
      {m with bodies := [4,4]}, {m with applications := [{a with admitted := false}]},
      {m with inbound := fun _ => some {decl with owner := "other"}}] do
    if review changed then throw (IO.userError "Invalid callback binding passed")
  for changed in [{p with closure := [1]}, {p with body := fun _ => some [.forbidden]},
      {p with closure := [1,2,3]}, {p with closure := [1,2,4]}] do
    if closed changed then throw (IO.userError "Invalid policy graph passed")
  IO.println "Callback review refused 9 inventory and 4 policy changes."

-- Keep the byte comparisons independent of the source and catalog guards.
-- A failure here cannot be hidden by an earlier manifest rejection.
def main : IO Unit := do
  reviewExample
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
