import VulnologyExamples.QuoteCardinalityExamples

namespace VulnologyTests.Proofs.QuoteCardinalityExamples

theorem cardinality_missing : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model absent) [7, 8]
) :=
CWE.QuoteCardinalityExamples.missing_quotes

theorem cardinality_empty_missing : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model absent) []
) :=
CWE.QuoteCardinalityExamples.missing_empty_quotes

theorem cardinality_missing_close : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model noClosing) [7, 8]
) :=
CWE.QuoteCardinalityExamples.missing_closing_quote

theorem cardinality_additional_close : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperAdditionalSpecialElementHandling (CWE.QuoteCardinalityExamples.model duplicateClosing) [7, 8]
) :=
CWE.QuoteCardinalityExamples.additional_closing_quote

theorem cardinality_additional_balanced : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperAdditionalSpecialElementHandling (CWE.QuoteCardinalityExamples.model unescaped) [7, 0, 0, 8]
) :=
CWE.QuoteCardinalityExamples.additional_balanced_quotes

theorem cardinality_encoded_all : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ∀ input required, ¬ ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model encode required) input ∧ ¬ ImproperAdditionalSpecialElementHandling (CWE.QuoteCardinalityExamples.model encode required) input
) :=
CWE.QuoteCardinalityExamples.encoded_all_safe

theorem cardinality_optional_missing : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ¬ ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model absent false) [7, 8]
) :=
CWE.QuoteCardinalityExamples.optional_absence_safe

theorem cardinality_repeated_event : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ¬ (CWE.QuotingExamples.rule true).Additional [⟨1, 3⟩, ⟨1, 3⟩]
) :=
CWE.QuoteCardinalityExamples.repeated_event_not_additional

theorem cardinality_coexist : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model noOpening) [7, 8] ∧ ImproperAdditionalSpecialElementHandling (CWE.QuoteCardinalityExamples.model noOpening) [7, 8]
) :=
CWE.QuoteCardinalityExamples.missing_and_additional_coexist

theorem cardinality_no_observation : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ∀ input, ¬ ImproperMissingSpecialElementHandling CWE.QuoteCardinalityExamples.missingObservation input ∧ ¬ ImproperAdditionalSpecialElementHandling CWE.QuoteCardinalityExamples.missingObservation input
) :=
CWE.QuoteCardinalityExamples.no_observation_safe

theorem cardinality_correct_rejection : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ∀ input, ¬ ImproperMissingSpecialElementHandling (rejecting absent) input ∧ ¬ ImproperAdditionalSpecialElementHandling (rejecting duplicateClosing) input
) :=
CWE.QuoteCardinalityExamples.correct_rejection_safe

theorem cardinality_extra_not_missing : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ¬ ImproperMissingSpecialElementHandling (CWE.QuoteCardinalityExamples.model unescaped) [7, 0, 0, 8]
) :=
CWE.QuoteCardinalityExamples.additional_without_missing

theorem cardinality_missing_lifts_138 : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperSpecialElementNeutralization (CWE.QuoteCardinalityExamples.model absent).observed.elements [7, 8]
) :=
CWE.missingSpecialElementHandling_implies_improperSpecialElementNeutralization CWE.QuoteCardinalityExamples.missing_quotes

theorem cardinality_extra_lifts_138 : (
open CWE CWE.QuotingExamples CWE.QuoteCardinalityExamples in ImproperSpecialElementNeutralization (CWE.QuoteCardinalityExamples.model duplicateClosing).observed.elements [7, 8]
) :=
CWE.additionalSpecialElementHandling_implies_improperSpecialElementNeutralization CWE.QuoteCardinalityExamples.additional_closing_quote

end VulnologyTests.Proofs.QuoteCardinalityExamples
