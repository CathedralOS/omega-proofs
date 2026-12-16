import PsiCliLock

namespace Omega.Synchronization.Compiler.CliRuns
open ExitWire

-- Coordinates in the pinned CLI only. The execution tag is independent
-- of both the symbol spelling and the effect reported by the host.
inductive Action where
  | zeroed (typeId : Nat)
  | shared | mutableView | retirePlain | bytes | retireBytes
  deriving DecidableEq

structure Slot where
  id : Nat
  pos : Nat
  placement : Nat
  element : Nat
  action : Action
  deriving DecidableEq

def slots : List Slot := [
  ⟨207,36435631,22558,1498,.zeroed 336⟩,
  ⟨208,36436329,22558,1498,.mutableView⟩,
  ⟨209,36436757,22558,1498,.retirePlain⟩,
  ⟨210,36437373,22582,3843,.zeroed 970⟩,
  ⟨211,36438071,22582,3843,.mutableView⟩,
  ⟨212,36438597,22582,3843,.retirePlain⟩,
  ⟨213,36439213,22604,22394,.shared⟩,
  ⟨214,36439641,22612,3893,.zeroed 989⟩,
  ⟨215,36440339,22612,3893,.mutableView⟩,
  ⟨216,36440767,22612,3893,.retirePlain⟩,
  ⟨217,36441383,22630,3923,.zeroed 997⟩,
  ⟨218,36442081,22630,3923,.mutableView⟩,
  ⟨219,36442509,22630,3923,.retirePlain⟩,
  ⟨220,36443125,22648,3964,.zeroed 1010⟩,
  ⟨221,36443823,22648,3964,.mutableView⟩,
  ⟨222,36444251,22648,3964,.retirePlain⟩,
  ⟨223,36444867,22666,3991,.zeroed 1019⟩,
  ⟨224,36445565,22666,3991,.mutableView⟩,
  ⟨225,36445993,22666,3991,.retirePlain⟩,
  ⟨226,36446609,22684,4044,.zeroed 1029⟩,
  ⟨227,36447307,22684,4044,.mutableView⟩,
  ⟨228,36447735,22684,4044,.retirePlain⟩,
  ⟨229,36448351,22702,4048,.zeroed 1031⟩,
  ⟨230,36449049,22702,4048,.mutableView⟩,
  ⟨231,36449477,22702,4048,.retirePlain⟩,
  ⟨232,36450093,22720,2376,.zeroed 624⟩,
  ⟨233,36450791,22720,2376,.mutableView⟩,
  ⟨234,36451219,22720,2376,.retirePlain⟩,
  ⟨235,36451835,22738,4062,.zeroed 1042⟩,
  ⟨236,36452533,22738,4062,.mutableView⟩,
  ⟨237,36452961,22738,4062,.retirePlain⟩,
  ⟨238,36453577,22604,22394,.mutableView⟩,
  ⟨239,36454005,22604,0,.retireBytes⟩,
  ⟨240,36454616,22604,0,.bytes⟩]

def Action.name : Action → String
  | .zeroed _ => "initialize_zeroed"
  | .shared => "as_slice"
  | .mutableView => "as_mut_slice"
  | .retirePlain => "retire_plain"
  | .bytes => "initialize_zeroed_bytes"
  | .retireBytes => "retire_byte_run"

private def execution : Action → Read Unit
  | .zeroed ty => do tag 18; need (ty != 0 && (← word64) == ty) "wrong zeroed element"
  | .shared => do tag 15; tag 0
  | .mutableView => do tag 15; tag 1
  | .retirePlain => do tag 16; tag 2
  | .bytes => do tag 16; tag 0
  | .retireBytes => do tag 16; tag 1

private def readAt (spans : Identities) (s : Slot) : Read Unit := do
  need ((← word64) == s.id) "wrong Run boundary"
  tag 1
  let c ← get
  digest
  let machine ← word32
  ident; ident; table ident
  let call ← word32
  ident
  let repeated ← get
  digest
  need (c.bytes.extract c.pos (c.pos+32) == c.bytes.extract repeated.pos (repeated.pos+32))
    "Run schema differs"
  tag 0; tag 0; tag 1
  ident; ident; ident
  let declared ← ServiceWire.nameAt spans (← word32)
  let symbol := "Run::" ++ s.action.name
  need (declared.startsWith ("toolchain::declaration(path(" ++ symbol ++ "),")) "wrong Run declaration"
  let name ← ServiceWire.nameAt spans call
  need (name.startsWith (r#"named-callable(path(nominal\(toolchain-owner\,path\("# ++ symbol ++
    "$specialized$")) "wrong Run specialization"
  digest; tag 0
  need ((← count) == (if s.element == 0 then 1 else 2)) "wrong Run arity"
  tag 0; need ((← word32) == s.placement && s.placement < spans.size) "wrong placement"
  if s.element != 0 then
    tag 0; need ((← word32) == s.element && s.element < spans.size) "wrong element"
  execution s.action
  tag 0
  need ((← word32) == call && (← word32) == machine) "wrong Run signature"

def matchesSlot (b : ByteArray) (spans : Identities) (s : Slot) : Bool :=
  ((readAt spans s).run' ⟨b,s.pos,b.size,spans.size⟩).isOk

-- An installed table must bind each sealed operation exactly once as a
-- local call with no guest target. In particular, never promote fact 253.
def installed (table : Hosted.Link.Bindings) : Bool :=
  slots.all fun s => decide (table.filter (fun r => r.1 / 2 == s.id) = [(2*s.id,12,0)])

theorem local_only {table} (ok : installed table = true)
    {s} (mem : s ∈ slots) (env : Serial.Environment) (reply : Serial.LocalReply) :
    table.filter (fun r => r.1 / 2 == s.id) = [(2*s.id,12,0)] ∧
    Serial.targets env (Serial.decode (38,12)) (Serial.localState reply) ∧
    Serial.localState reply ≠ .internal ∧ Serial.localState reply ≠ .outside ∧
    Serial.localState reply ≠ .reentered := by
  simp only [installed,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok s mem,(Serial.installed_local env reply).2⟩

#print axioms local_only
end Omega.Synchronization.Compiler.CliRuns
