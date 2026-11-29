import SemanticCertificate
import FunctionEtaKeys

namespace Omega.Consistency.SemanticCertificate
open Omega.Dependent Omega.IndexTyping Omega.FormationTyping Declarative SemanticTyping
open Omega.KeyTable Omega.KeyFraming CertificateKeys

theorem packet_sound {codec : RowCodec Payload Bytes} (pr : Prefix codec)
    (api : Arena Payload A K) (start : A) (packet suppliedKey callerKey : Encoding Payload)
    (input : Written codec packet witness attached) (key : Written codec suppliedKey attached attached)
    (caller : Written codec callerKey requested requested) (roomPacket : packet.rows.length ≤ api.room start)
    (roomKey : suppliedKey.rows.length ≤ api.room start) (roomCaller : callerKey.rows.length ≤ api.room start)
    (ok : readAndCheck pr api start packet.bytes suppliedKey.bytes callerKey.bytes readLimit
      (checkClosed steps depth limit rounds fuel) = some last) :
    attached = requested ∧ ValueEquality .empty witness witness requested ∧ Sorted 0 .empty requested := by
  obtain ⟨same,accepted⟩ := checked_original_roots pr api start packet suppliedKey callerKey input key caller
    roomPacket roomKey roomCaller _ ok
  obtain ⟨typed,sorted⟩ := checked_witness accepted
  exact ⟨same,typed.interpret,sorted⟩

#print axioms packet_sound
end Omega.Consistency.SemanticCertificate
