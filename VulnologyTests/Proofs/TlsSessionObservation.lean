import Vulnology.CWE.TlsSessionObservation

namespace VulnologyTests.Proofs.TlsSessionObservation

theorem case_327_tls_no_handshake : (
open CWE.TLSExchange in (⟨none, false⟩ : Observation).atPhase .handshake = none
) :=
by decide

theorem case_327_tls_handshake_without_app : (
open CWE.TLSExchange in (⟨some .tls12, false⟩ : Observation).atPhase .handshake = some .tls12
) :=
by decide

theorem case_327_tls_no_application_use : (
open CWE.TLSExchange in (⟨some .tls12, false⟩ : Observation).atPhase .application = none
) :=
by decide

theorem case_327_tls_application_used : (
open CWE.TLSExchange in (⟨some .tls13, true⟩ : Observation).atPhase .application = some .tls13
) :=
by decide

end VulnologyTests.Proofs.TlsSessionObservation
