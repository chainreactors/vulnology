import Vulnology.Mod.SpecialElementValidity

namespace VulnologyTests.Proofs.SpecialElementValidity

theorem invalid_special_use : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ImproperInvalidSpecialElementHandling (model raw 1) [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.invalid_record_use

theorem invalid_special_use_lifts_138 : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ImproperSpecialElementNeutralization (model raw 1).elements [7, 0, 8]
) :=
CWE.improperInvalidSpecialElementHandling_implies_improperSpecialElementNeutralization CWE.SpecialElementValidityExamples.invalid_record_use

theorem valid_syntax_may_change_meaning : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ImproperSpecialElementNeutralization (model raw 2).elements [7, 0, 8] ∧ ¬ ImproperInvalidSpecialElementHandling (model raw 2) [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.legal_syntax_can_still_change_interpretation

theorem invalid_special_quoted_all : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ∀ input maximumRecords, ¬ ImproperInvalidSpecialElementHandling (model quoted maximumRecords) input
) :=
CWE.SpecialElementValidityExamples.quoted_all_grammars_safe

theorem invalid_special_no_user_control : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ∀ input, ¬ ImproperInvalidSpecialElementHandling noUserControl input
) :=
CWE.SpecialElementValidityExamples.uncontrolled_not_user_input

theorem invalid_special_other_wire : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ¬ ImproperInvalidSpecialElementHandling invalidOtherWire [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.unrelated_invalidity_not_a_witness

theorem invalid_special_other_outcome : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ¬ ImproperInvalidSpecialElementHandling invalidOtherOutcome [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.unrelated_outcome_not_a_witness

theorem invalid_special_empty_input : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ∀ maximumRecords, ¬ ImproperInvalidSpecialElementHandling (model raw maximumRecords) []
) :=
CWE.SpecialElementValidityExamples.empty_input_safe

theorem invalid_special_no_construction : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ImproperInvalidSpecialElementHandling notConstructed [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.construction_not_required

theorem invalid_special_parse_failure : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ImproperInvalidSpecialElementHandling strictModel [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.parse_failure_is_an_outcome

theorem case_159_to_138 : (
open CWE in ∀ {Input Wire Meaning : Type} {m : SpecialElementValidity Input Wire Meaning} {input : Input}, ImproperInvalidSpecialElementHandling m input → ImproperSpecialElementNeutralization m.elements input
) :=
CWE.improperInvalidSpecialElementHandling_implies_improperSpecialElementNeutralization

end VulnologyTests.Proofs.SpecialElementValidity
