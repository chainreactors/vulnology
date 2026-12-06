import VulnologyExamples.PairedQuotationExamples

namespace VulnologyTests.Proofs.PairedQuotationExamples

theorem paired_equal_markers : (
open CWE CWE.PairedQuotationExamples in PairedDelimiterNeutralization (model CWE.QuotingExamples.unescaped) [7, 0, 0, 8]
) :=
CWE.PairedQuotationExamples.equal_markers_group_changes

theorem paired_equal_markers_literal : (
open CWE CWE.PairedQuotationExamples in rule.opening = rule.closing
) :=
CWE.PairedQuotationExamples.opening_can_equal_closing

theorem paired_quote_encoding_all : (
open CWE CWE.PairedQuotationExamples in ∀ input, ¬ PairedDelimiterNeutralization (model CWE.QuotingExamples.encode) input
) :=
CWE.PairedQuotationExamples.quote_encoding_all_safe

end VulnologyTests.Proofs.PairedQuotationExamples
