import VulnologyExamples.ElementTypeExamples

namespace VulnologyTests.Proofs.ElementTypeExamples

theorem element_types_letter : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling (model raw) letterClaimingDigit
) :=
CWE.ElementTypeExamples.actual_letter

theorem element_types_other : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling (model raw) punctuation
) :=
CWE.ElementTypeExamples.other_actual_type

theorem element_types_mixed : (
open CWE CWE.ElementTypeExamples in ImproperUnexpectedDataTypeHandling (model raw) mixed
) :=
CWE.ElementTypeExamples.one_bad_field

theorem element_types_digit : (
open CWE CWE.ElementTypeExamples in ¬ ImproperUnexpectedDataTypeHandling (model raw) digitClaimingLetter
) :=
CWE.ElementTypeExamples.actual_digit_safe

theorem element_types_value_error : (
open CWE CWE.ElementTypeExamples in ¬ ImproperUnexpectedDataTypeHandling (model wrongValue) digitClaimingLetter
) :=
CWE.ElementTypeExamples.value_error_not_type_error

theorem element_types_allowed_type : (
open CWE CWE.ElementTypeExamples in ∀ input, ¬ ImproperUnexpectedDataTypeHandling flexible input
) :=
CWE.ElementTypeExamples.allowed_type_not_error

theorem element_types_unobserved : (
open CWE CWE.ElementTypeExamples in ¬ ImproperUnexpectedDataTypeHandling unobserved letterClaimingDigit
) :=
CWE.ElementTypeExamples.no_observation

theorem element_types_not_received : (
open CWE CWE.ElementTypeExamples in ¬ ImproperUnexpectedDataTypeHandling notReceived letterClaimingDigit
) :=
CWE.ElementTypeExamples.not_received

theorem element_types_outside : (
open CWE CWE.ElementTypeExamples in ¬ ImproperUnexpectedDataTypeHandling outside letterClaimingDigit
) :=
CWE.ElementTypeExamples.outside_scope

theorem element_types_rejection : (
open CWE CWE.ElementTypeExamples in ∀ input, ¬ ImproperUnexpectedDataTypeHandling (model (fun _ => none)) input
) :=
CWE.ElementTypeExamples.correct_rejection

theorem element_types_repaired_all : (
open CWE CWE.ElementTypeExamples in ∀ input, ¬ ImproperUnexpectedDataTypeHandling (model repaired) input
) :=
CWE.ElementTypeExamples.repaired_all_safe

theorem element_types_claim_ignored : (
open CWE CWE.ElementTypeExamples in ∀ field claimed, typeOf { field with claimed := claimed } = typeOf field
) :=
CWE.ElementTypeExamples.claimed_type_ignored

theorem element_types_digit_iff : (
open CWE CWE.ElementTypeExamples in ∀ field, typeOf field = .digit ↔ Digit field
) :=
CWE.ElementTypeExamples.typeOf_digit_iff

theorem element_types_actual_letter_tag : (
open CWE CWE.ElementTypeExamples in typeOf ⟨0, 65, .digit⟩ = .letter
) :=
CWE.ElementTypeExamples.actual_letter_classification

theorem element_types_actual_digit_tag : (
open CWE CWE.ElementTypeExamples in typeOf ⟨0, 55, .letter⟩ = .digit
) :=
CWE.ElementTypeExamples.actual_digit_classification

theorem element_types_no_element : (
open CWE CWE.ElementTypeExamples in ¬ ImproperUnexpectedDataTypeHandling (model wrongValue) []
) :=
CWE.ElementTypeExamples.absence_of_elements

theorem element_types_lifts_228 : (
open CWE CWE.ElementTypeExamples in ImproperSyntacticStructureHandling ((model raw).observed.syntaxHandling (model raw).Unexpected) letterClaimingDigit
) :=
CWE.unexpectedDataTypeHandling_implies_improperSyntacticStructureHandling CWE.ElementTypeExamples.actual_letter

theorem element_types_repair_accepts_digit : (
open CWE CWE.ElementTypeExamples in repaired digitClaimingLetter = some [7]
) :=
by rfl

theorem element_types_repair_rejects_letter : (
open CWE CWE.ElementTypeExamples in repaired letterClaimingDigit = none
) :=
by rfl

theorem element_types_repair_rejects_mixed : (
open CWE CWE.ElementTypeExamples in repaired mixed = none
) :=
by rfl

end VulnologyTests.Proofs.ElementTypeExamples
