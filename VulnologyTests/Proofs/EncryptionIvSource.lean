import Vulnology.CWE.EncryptionIvSource

namespace VulnologyTests.Proofs.EncryptionIvSource

theorem case_323_1204_source_certificate : (
open CWE CWE.EncryptionIV in ∀ e : Go.Evidence, e.certified
) :=
CWE.EncryptionIV.Go.Evidence.certificate

theorem case_1204_actual_issued_iv : (
open CWE CWE.EncryptionIV in ∀ (e : Go.Evidence) d c, GenerationOfWeakInitializationVector (e.stream.model d) (e.stream.requirements d) c ↔ (e.stream.vector d c).isSome = true ∧ e.weakIfGenerated = true
) :=
CWE.EncryptionIV.Go.Evidence.weak_iff

end VulnologyTests.Proofs.EncryptionIvSource
