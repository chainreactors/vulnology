import Vulnology.CWE.ParserInputAssessmentProperties

namespace VulnologyTests.Proofs.ParserInputAssessmentProperties

theorem case_115_selected_receipt_retains_complete_source_identity : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserInputInterpretation CWE.ParserInputAssessment in ∀ component result receipt, observedReceipt component result = .ok receipt → ∃ known observation, result = .completed known observation ∧ observation.actual = some (receipts known) ∧ (receipt = (receipts known).1 ∨ receipt = (receipts known).2) ∧ receipt.component = component
) :=
CWE.ParserInputAssessment.selected_receipt_is_actual

theorem case_115_positive_assessment_retains_complete_source_witness : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserInputInterpretation CWE.ParserInputAssessment in ∀ specification result, assess (some specification) result = .ok true → ∃ known observation receipt, result = .completed known observation ∧ observation.actual = some (receipts known) ∧ (receipt = (receipts known).1 ∨ receipt = (receipts known).2) ∧ receipt.component = specification.component ∧ MisinterpretationOfInput (model receipt specification) ()
) :=
CWE.ParserInputAssessment.positive_assessment_has_source_witness

end VulnologyTests.Proofs.ParserInputAssessmentProperties
