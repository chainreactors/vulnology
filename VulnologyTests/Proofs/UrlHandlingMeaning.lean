import Vulnology.CWE.UrlHandlingMeaning

namespace VulnologyTests.Proofs.UrlHandlingMeaning

theorem case_177_to_172_completed_decoder_loses_the_approved_byte_meaning : (
open CWE CWE.UrlHandlingRuntime in ∀ {dialect plan request bytes}, ImproperHandlingOfUrlEncoding (model dialect (evaluate plan)) request → approvedOutcome dialect request.bytes = .value bytes → (evaluate plan request).completedDecoding → ImproperEncodingOrDecoding (coding dialect plan) request
) :=
open CWE CWE.UrlHandlingRuntime in fun wrong approved completed => wrongHandling_changesDecodedMeaning wrong approved completed

end VulnologyTests.Proofs.UrlHandlingMeaning
