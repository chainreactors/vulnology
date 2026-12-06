import Vulnology.Mod.QuotingSyntax

namespace VulnologyTests.Proofs.QuotingSyntax

theorem quote_injected : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model unescaped) [7, 0, 8]
) :=
CWE.QuotingExamples.injected_quote

theorem quote_absent : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model absent) [7, 8]
) :=
CWE.QuotingExamples.absent_quotes

theorem quote_empty_absence : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model absent) []
) :=
CWE.QuotingExamples.empty_missing_quotes

theorem quote_duplicate : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model duplicateClosing) [7, 8]
) :=
CWE.QuotingExamples.duplicate_closing

theorem quote_malformed : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model noClosing) [7, 8]
) :=
CWE.QuotingExamples.malformed_quoting

theorem quote_balanced_injection : (
open CWE CWE.QuotingExamples in ImproperQuotingSyntaxNeutralization (model unescaped) [7, 0, 0, 8]
) :=
CWE.QuotingExamples.balanced_injection

theorem quote_balanced_tree : (
open CWE CWE.QuotingExamples in parse (unescaped [7, 0, 0, 8]) = some (.quoted [[7], [8]])
) :=
CWE.QuotingExamples.balanced_injection_tree

theorem quote_literal_data : (
open CWE CWE.QuotingExamples in parse (encode [7, 0, 8]) = some (.quoted [[7, 0, 8]])
) :=
CWE.QuotingExamples.literal_quote_data_preserved

theorem quote_encoded_all : (
open CWE CWE.QuotingExamples in ∀ input required, ¬ ImproperQuotingSyntaxNeutralization (model encode required) input
) :=
CWE.QuotingExamples.encoded_all_rules_safe

theorem quote_optional_absence : (
open CWE CWE.QuotingExamples in ¬ ImproperQuotingSyntaxNeutralization (model absent false) [7, 8]
) :=
CWE.QuotingExamples.optional_absence_not_a_defect

theorem quote_repeated_event : (
open CWE CWE.QuotingExamples in ¬ (rule true).QuoteDefect .duplicate ⟨[⟨1, 3⟩, ⟨1, 3⟩], true⟩
) :=
CWE.QuotingExamples.repeated_event_not_duplicate

theorem quote_no_observation : (
open CWE CWE.QuotingExamples in ∀ input, ¬ ImproperQuotingSyntaxNeutralization missingObservation input
) :=
CWE.QuotingExamples.missing_observation_safe

theorem quote_lifts_138 : (
open CWE CWE.QuotingExamples in ImproperSpecialElementNeutralization (model unescaped).observed.elements [7, 0, 8]
) :=
CWE.quotingSyntaxNeutralization_implies_improperSpecialElementNeutralization CWE.QuotingExamples.injected_quote

theorem quote_duplicate_evidence_preserves_extra : (
open CWE CWE.QuotingExamples in (rule true).QuoteDefect .duplicate ⟨[⟨1, 3⟩, ⟨1, 3⟩, ⟨1, 4⟩], true⟩
) :=
CWE.QuotingExamples.duplicate_evidence_does_not_hide_extra

theorem case_149_to_138 : (
open CWE in ∀ {Input Wire Meaning : Type} {m : QuotingSyntax Input Wire Meaning} {input : Input}, ImproperQuotingSyntaxNeutralization m input → ImproperSpecialElementNeutralization m.observed.elements input
) :=
CWE.quotingSyntaxNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_149 : (
open CWE CWE.QuotingExamples in ImproperSpecialElementNeutralization (model absent false).observed.elements [7, 8] ∧ ¬ ImproperQuotingSyntaxNeutralization (model absent false) [7, 8]
) :=
by
  have changed := CWE.quotingSyntaxNeutralization_implies_improperSpecialElementNeutralization CWE.QuotingExamples.absent_quotes
  exact ⟨changed, CWE.QuotingExamples.optional_absence_not_a_defect⟩

end VulnologyTests.Proofs.QuotingSyntax
