import VulnologyTests.Assert
import VulnologyExamples.PairedQuotationExamples

namespace VulnologyTests.Rejections.PairedQuotationExamples

-- paired-equal-markers-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.PairedQuotationExamples in PairedDelimiterNeutralization (model CWE.QuotingExamples.encode) [7, 0, 0, 8]
) :=
CWE.PairedQuotationExamples.equal_markers_group_changes

-- paired-quote-unescaped-safe-overclaim
expect_proof_error
example : (
open CWE CWE.PairedQuotationExamples in ¬ PairedDelimiterNeutralization (model CWE.QuotingExamples.unescaped) [7, 0, 0, 8]
) :=
CWE.PairedQuotationExamples.quote_encoding_all_safe [7, 0, 0, 8]

end VulnologyTests.Rejections.PairedQuotationExamples
