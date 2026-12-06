import Vulnology.CWE.HttpInsteadOfHttps

namespace VulnologyTests.Proofs.HttpInsteadOfHttps

theorem case_1428_provided : (
open CWE CWE.WebProtocolChoice in
UseOfHTTPInsteadOfHTTPS (one true false true) ()
) :=
(CWE.WebProtocolChoice.one_iff ..).mpr ⟨Or.inl rfl, rfl⟩

theorem case_1428_relied_on : (
open CWE CWE.WebProtocolChoice in
UseOfHTTPInsteadOfHTTPS (one false true true) ()
) :=
(CWE.WebProtocolChoice.one_iff ..).mpr ⟨Or.inr rfl, rfl⟩

theorem case_1428_no_http : (
open CWE CWE.WebProtocolChoice in
¬ UseOfHTTPInsteadOfHTTPS (one false false true) ()
) :=
CWE.WebProtocolChoice.no_http_selected

theorem case_1428_unavailable : (
open CWE CWE.WebProtocolChoice in
¬ UseOfHTTPInsteadOfHTTPS (one true false false) ()
) :=
CWE.WebProtocolChoice.https_unavailable

theorem case_1428_other_target : (
open CWE CWE.WebProtocolChoice in
¬ UseOfHTTPInsteadOfHTTPS (⟨fun _ t => t = true, fun _ _ => False, fun _ t => t = false⟩ : WebProtocolChoice Unit Bool) ()
) :=
CWE.WebProtocolChoice.different_target

theorem case_1428_without_319 : (
open CWE CWE.WebProtocolChoice in
UseOfHTTPInsteadOfHTTPS (one true false true) () ∧ ¬ CleartextTransmissionOfSensitiveData (WebTransport.publicPage.disclosure WebTransport.publicChannel) ()
) :=
CWE.WebProtocolChoice.public_without_319

theorem case_1428_to_319 : (
open CWE CWE.WebProtocolChoice in
∀ {O T I C R K A : Type} {m : WebProtocolChoice O T} {o : O}
  (d : DataDisclosure O I C R K A) (channel : T → K), UseOfHTTPInsteadOfHTTPS m o →
  (∀ t, (m.providesHTTP o t ∨ m.reliesOnHTTP o t) → m.httpsAvailable o t →
    ∃ c, d.handling.Present o c (.transmitted (channel t)) ∧ d.handling.cleartext c (d.handling.information o) ∧
      ∃ a, d.canObserve a (.transmitted (channel t)) c ∧ ¬ d.authorized a (d.handling.information o)) →
  d.handling.Relevant o → CleartextTransmissionOfSensitiveData d o
) :=
CWE.WebProtocolChoice.to_319

end VulnologyTests.Proofs.HttpInsteadOfHttps
