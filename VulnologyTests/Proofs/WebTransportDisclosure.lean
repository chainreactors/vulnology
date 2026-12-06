import Vulnology.CWE.WebTransportDisclosure

namespace VulnologyTests.Proofs.WebTransportDisclosure

theorem case_5_to_319 : (
open CWE CWE.WebTransport in ∀ (e : Exchange) (p : ChannelReview), J2EETransmissionWithoutEncryption e → (p.sensitive = true ∨ p.critical = true) → p.clearRepresentation = true → p.observable = true → p.authorized = false → CleartextTransmissionOfSensitiveData (e.disclosure p) ()
) :=
CWE.WebTransport.to_319

theorem case_5_public_data : (
open CWE CWE.WebTransport in J2EETransmissionWithoutEncryption publicPage ∧ ¬ CleartextTransmissionOfSensitiveData (publicPage.disclosure publicChannel) ()
) :=
CWE.WebTransport.public_page_without_319

end VulnologyTests.Proofs.WebTransportDisclosure
