import Vulnology.CWE.CWE113HttpHeaderNeutralization
import Vulnology.CWE.CWE93CrlfNeutralization

namespace VulnologyTests.Proofs.CWE113HttpHeaderNeutralization__CWE93CrlfNeutralization

theorem case_113_to_93_active_crlf_span_in_the_emitted_header : (
open CWE in ∀ {I W M T A : Type} (header : HTTPHeaderNeutralization I W M T A)
    (line : CRLFNeutralization I W M T) (input : I),
  header.use = line.use →
  (∀ wire use direction start length, header.includedInHeaders input wire use direction →
    header.use.ResidualAt input wire use start length → header.headerUses input wire use direction →
    line.HasCRLF wire use ∧ line.crlfUses input wire use) →
  ImproperHTTPHeaderNeutralization header input → ImproperCRLFNeutralization line input
) :=
by
  intro I W M T A header line input same control
  rintro ⟨scope, received, _, direction, wire, use, start, length, _, included, residual, active⟩
  have span := control wire use direction start length included residual active
  rw [same] at scope received residual
  exact ⟨scope, received, wire, use, start, length, residual, span⟩

end VulnologyTests.Proofs.CWE113HttpHeaderNeutralization__CWE93CrlfNeutralization
