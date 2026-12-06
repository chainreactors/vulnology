import VulnologyTests.Assert
import VulnologyExamples.QuoteCardinalityExamples

namespace VulnologyTests.Rejections.QuoteCardinalityExamples

-- cardinality-missing-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model encode) [7, 8]
) :=
CWE.QuoteCardinalityExamples.missing_quotes

-- cardinality-empty-missing-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model encode) []
) :=
CWE.QuoteCardinalityExamples.missing_empty_quotes

-- cardinality-missing-close-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model encode) [7, 8]
) :=
CWE.QuoteCardinalityExamples.missing_closing_quote

-- cardinality-additional-close-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperAdditionalSpecialElementHandling (CWE.QuoteCardinalityExamples.model encode) [7, 8]
) :=
CWE.QuoteCardinalityExamples.additional_closing_quote

-- cardinality-additional-balanced-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperAdditionalSpecialElementHandling (CWE.QuoteCardinalityExamples.model encode) [7, 0, 0, 8]
) :=
CWE.QuoteCardinalityExamples.additional_balanced_quotes

-- cardinality-optional-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model absent false) [7, 8]
) :=
CWE.QuoteCardinalityExamples.missing_quotes

-- cardinality-rejected-missing-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperMissingSpecialElementHandling (rejecting absent) [7, 8]
) :=
CWE.QuoteCardinalityExamples.missing_quotes

-- cardinality-rejected-extra-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperAdditionalSpecialElementHandling (rejecting duplicateClosing) [7, 8]
) :=
CWE.QuoteCardinalityExamples.additional_closing_quote

-- cardinality-extra-implies-missing-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model unescaped) [7, 0, 0, 8]
) :=
CWE.QuoteCardinalityExamples.missing_quotes

end VulnologyTests.Rejections.QuoteCardinalityExamples
