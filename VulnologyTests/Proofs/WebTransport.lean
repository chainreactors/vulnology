import Vulnology.CWE.WebTransport

namespace VulnologyTests.Proofs.WebTransport

theorem case_5_configured_exchange : (
open CWE CWE.WebTransport in ∀ e : Exchange, J2EETransmissionWithoutEncryption e ↔ e.enterpriseApplication = true ∧ e.throughConfiguration = true ∧ e.outcome.unencrypted = true ∧ e.payloadEncrypted = false
) :=
fun _ => Iff.rfl

theorem case_5_no_delivery : (
open CWE CWE.WebTransport in ¬ J2EETransmissionWithoutEncryption ⟨true,true,.notDelivered,false⟩
) :=
by decide

theorem case_5_payload_protection : (
open CWE CWE.WebTransport in ¬ J2EETransmissionWithoutEncryption ⟨true,true,.clear,true⟩
) :=
by decide

theorem case_5_integrity_only : (
open CWE CWE.WebTransport in J2EETransmissionWithoutEncryption ⟨true,true,.integrityOnly,false⟩
) :=
by decide

end VulnologyTests.Proofs.WebTransport
