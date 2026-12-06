import Vulnology.CWE.EncryptionIvEnvelope

namespace VulnologyTests.Proofs.EncryptionIvEnvelope

theorem case_323_existing_envelope_hidden_nonces : (
open CWE CWE.EncryptionIV in ∀ e : Envelope.Pair, (∃ n, ReusingNonceKeyPair (e.uses (fun _ => 0) n) false true) ∧ (∃ n, ¬ ReusingNonceKeyPair (e.uses (fun _ => 0) n) false true)
) :=
CWE.EncryptionIV.Envelope.Pair.opaque_nonce

theorem case_1204_existing_envelope_hidden_volume : (
open CWE CWE.EncryptionIV in ∀ (e : Envelope.Pair) ids ns total c, GenerationOfWeakInitializationVector (e.uses ids ns) (Envelope.randomGCM total) c ↔ 2^32 < total
) :=
CWE.EncryptionIV.Envelope.Pair.opaque_volume

end VulnologyTests.Proofs.EncryptionIvEnvelope
