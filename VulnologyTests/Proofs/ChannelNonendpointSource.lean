import Vulnology.CWE.ChannelNonendpointSource

namespace VulnologyTests.Proofs.ChannelNonendpointSource

theorem case_300_record_assurance : (
open CWE CWE.ChannelBoundary in ∀ r : TLS.Record, r.certified
) :=
CWE.ChannelBoundary.TLS.Record.certificate

end VulnologyTests.Proofs.ChannelNonendpointSource
