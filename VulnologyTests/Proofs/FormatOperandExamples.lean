import VulnologyExamples.FormatOperandExamples

namespace VulnologyTests.Proofs.FormatOperandExamples

theorem case_134_forwarded : (
open CWE CWE.FormatOperand CWE.FormatOperand.Calendar CWE.FormatOperand.Calendar.Examples in externalUse.violation
) :=
CWE.FormatOperand.Calendar.Examples.from_request

theorem case_134_managed_catalogue : (
open CWE CWE.FormatOperand CWE.FormatOperand.Calendar CWE.FormatOperand.Calendar.Examples in (use .strftime (pattern .managedCatalogue)).violation
) :=
CWE.FormatOperand.Calendar.Examples.external_catalogue

theorem case_134_only_data_supplied : (
open CWE CWE.FormatOperand CWE.FormatOperand.Calendar CWE.FormatOperand.Calendar.Examples in ¬ (use .strftime (pattern .product)).violation
) :=
CWE.FormatOperand.Calendar.Examples.external_data_only

theorem case_134_non_format_callee : (
open CWE CWE.FormatOperand CWE.FormatOperand.Calendar CWE.FormatOperand.Calendar.Examples in ¬ (use .label (pattern .request)).violation
) :=
CWE.FormatOperand.Calendar.Examples.other_callee

theorem case_134_non_string_operand : (
open CWE CWE.FormatOperand CWE.FormatOperand.Calendar CWE.FormatOperand.Calendar.Examples in ¬ (use .strftime publicDay).violation
) :=
CWE.FormatOperand.Calendar.Examples.non_string

theorem case_134_skipped : (
open CWE CWE.FormatOperand CWE.FormatOperand.Calendar CWE.FormatOperand.Calendar.Examples in ¬ (⟨none,"unprinted"⟩ : Observation).violation
) :=
CWE.FormatOperand.Calendar.Examples.no_call

theorem case_134_without_20 : (
open CWE CWE.FormatOperand CWE.FormatOperand.Calendar CWE.FormatOperand.Calendar.Examples in externalUse.violation ∧ ¬ ∃ b, ImproperInputValidation (externalUse.model.validation () (fun _ => False) (fun _ => True) (fun _ => none)) b
) :=
CWE.FormatOperand.Calendar.Examples.validation_boundary

theorem case_134_without_668 : (
open CWE CWE.FormatOperand CWE.FormatOperand.Calendar CWE.FormatOperand.Calendar.Examples in externalUse.violation ∧ ¬ ExposureOfResourceToWrongSphere (externalUse.model.provision approved (fun _ _ _ _ _ _ => True)) ()
) :=
CWE.FormatOperand.Calendar.Examples.exposure_boundary

end VulnologyTests.Proofs.FormatOperandExamples
