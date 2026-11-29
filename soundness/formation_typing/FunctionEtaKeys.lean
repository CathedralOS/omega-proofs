import FunctionEtaCertificate
import CertificateKeys

namespace Omega.FormationTyping.FunctionEtaCertificate
open Omega.Dependent Omega.KeyTable Omega.KeyFraming CertificateKeys

-- A caller may write its key in a separate arena. The read-after-write
-- theorem binds both packet roots before applying the eta-aware checker.
theorem packet_sound {codec : RowCodec Payload Bytes} (pr : Prefix codec)
    (api : Arena Payload A K) (start : A) (packet suppliedKey callerKey : Encoding Payload)
    (input : Written codec packet witness attached) (key : Written codec suppliedKey attached attached)
    (caller : Written codec callerKey requested requested) (roomPacket : packet.rows.length ≤ api.room start)
    (roomKey : suppliedKey.rows.length ≤ api.room start) (roomCaller : callerKey.rows.length ≤ api.room start)
    (ok : readAndCheck pr api start packet.bytes suppliedKey.bytes callerKey.bytes readLimit
      (checkClosedWith mode limit steps depth rounds fuel) = some last) :
    attached = requested ∧ Checked 0 .empty witness requested ∧ Declarative.Sorted 0 .empty requested := by
  obtain ⟨target,accepted⟩ := checked_original_roots pr api start packet suppliedKey callerKey input key caller
    roomPacket roomKey roomCaller _ ok
  exact ⟨target,check_closed_sound accepted⟩

#print axioms packet_sound
end Omega.FormationTyping.FunctionEtaCertificate
