import VulnologyTests.Assert
import Vulnology.Mod.QuotingSyntax

namespace VulnologyTests.Rejections.QuotingSyntax

-- quote-injected-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model encode) [7, 0, 8]
) :=
CWE.QuotingExamples.injected_quote

-- quote-absent-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model encode) [7, 8]
) :=
CWE.QuotingExamples.absent_quotes

-- quote-duplicate-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model encode) [7, 8]
) :=
CWE.QuotingExamples.duplicate_closing

-- quote-malformed-encoded-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model encode) [7, 8]
) :=
CWE.QuotingExamples.malformed_quoting

-- quote-optional-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model absent false) [7, 8]
) :=
CWE.QuotingExamples.absent_quotes

-- quote-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization missingObservation [7, 0, 8]
) :=
CWE.QuotingExamples.injected_quote

-- quote-unescaped-safe-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples in ¬ ImproperQuotingSyntaxNeutralization (model unescaped) [7, 0, 8]
) :=
CWE.QuotingExamples.encoded_all_rules_safe [7, 0, 8] true

-- quote-duplicate-event-overclaim
expect_proof_error
example : (
open CWE CWE.QuotingExamples in (rule true).QuoteDefect .duplicate ⟨[⟨1, 3⟩, ⟨1, 3⟩], true⟩
) :=
by exact (show (CWE.QuotingExamples.rule true).QuoteDefect .duplicate ⟨[⟨1, 3⟩, ⟨1, 4⟩], true⟩ from ⟨1, by decide, by decide⟩)

end VulnologyTests.Rejections.QuotingSyntax
