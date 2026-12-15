import PsiServiceBuild

open Omega.Synchronization.Compiler.ServiceBuild

open Omega.Synchronization.Compiler.SourceDigest

-- Unkeyed BLAKE3 vectors with input byte i equal to i mod 251. Include
-- exact block/chunk boundaries, partial final blocks and uneven trees.
private def vectors : List (Nat × String) :=
  [(0, "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"),
   (1, "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213"),
   (63, "e9bc37a594daad83be9470df7f7b3798297c3d834ce80ba85d6e207627b7db7b"),
   (64, "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"),
   (65, "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee"),
   (1023, "10108970eeda3eb932baac1428c7a2163b0e924c9a9e25b35bba72b28f70bd11"),
   (1024, "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7"),
   (1025, "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444"),
   (2048, "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a"),
   (2049, "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030"),
   (3072, "b98cb0ff3623be03326b373de6b9095218513e64f1ee2edd2525c7ad1e5cffd2"),
   (4096, "015094013f57a5277b59d8475c0501042c0b642e531b0a1c8f58d2163229e969"),
   (4097, "9b4052b38f1c5fc8b1f9ff7ac7b27cd242487b3d890d15c96a1c25b8aa0fb995"),
   (31744, "62b6960e1a44bcc1eb1a611a8d6235b6b4b78f32e7abc4fb4c6cdcce94895c47"),
   (500000, "815cbd1bed179455c429e644400c99131b17c6ad70cfc9b59270bac86949f00f")]

private def hex (bytes : ByteArray) : String :=
  String.ofList (bytes.data.toList.flatMap fun x =>
    [(x.toNat / 16).digitChar, (x.toNat % 16).digitChar])

private def check (src : ByteArray) (expected : String) : IO Unit := do
  let got := hex (digest src)
  unless got = expected do
    throw (IO.userError s!"BLAKE3 mismatch for {src.size} bytes, expected {expected}, got {got}")

def main : IO Unit := do
  check "abc".toUTF8 "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
  for (n, expected) in vectors do
    let src := ByteArray.mk (Array.ofFn (n := n) fun i => (i.val % 251).toUInt8)
    check src expected
  -- Fixed independent framing vectors. Count bytes, including a multibyte path.
  unless hex localContext = "4212cd27e123a2661233089b8923cbc90f0d4e2d54c0e81f40e050083538ba8c" do
    throw (IO.userError "local source context mismatch")
  let project : Project := ⟨"/tmp/omega/π", .empty⟩
  let plan : Plan := ⟨"cli_mvp", "entry_start", ["linux_x86_64"], ["ProcessExit"],
    "app", [], false, "services", "system", false, false⟩
  unless hex (project.owner plan) = "8f19405bf293d88b2eb7277d068b18b7d60a8aaad1418f9bdd6ad3a2a2e37876" do
    throw (IO.userError "local project identity mismatch")
  IO.println s!"BLAKE3 passed {vectors.length + 1} vectors and both identity checks"
