import Vulnology.CWE.CallerSpecificationSource

namespace VulnologyTests.Proofs.CallerSpecificationSource

theorem case_573_positive_assessment_is_exact : (
∀ report input receipt, CWE.CallerSpecification.Source.assess report input receipt = .ok true ↔ ∃ evidence, CWE.CallerSpecification.Source.inspect report input receipt = .ok evidence ∧ CWE.ImproperFollowingOfSpecificationByCaller evidence.model ()
) :=
CWE.CallerSpecification.Source.positive_assessment_iff

theorem case_573_negative_assessment_requires_inspection : (
∀ report input receipt, CWE.CallerSpecification.Source.assess report input receipt = .ok false ↔ ∃ evidence, CWE.CallerSpecification.Source.inspect report input receipt = .ok evidence ∧ ¬ CWE.ImproperFollowingOfSpecificationByCaller evidence.model ()
) :=
CWE.CallerSpecification.Source.negative_assessment_iff

theorem case_573_exact_error_preservation : (
∀ report input receipt reason, CWE.CallerSpecification.Source.assess report input receipt = .error reason ↔ CWE.CallerSpecification.Source.inspect report input receipt = .error reason
) :=
CWE.CallerSpecification.Source.assessment_preserves_exact_failure

theorem case_573_complete_audit_history : (
∀ occurrence report input receipt history, (CWE.CallerSpecification.Source.execute occurrence report input receipt history).2 = history ++ [⟨occurrence, CWE.CallerSpecification.Source.assess report input receipt⟩]
) :=
CWE.CallerSpecification.Source.all_assessments_preserve_history

theorem case_573_receipt_binds_exact_scope_standard_specification_and_observation : (
∀ receipt scope usage standard specification required, CWE.CallerSpecification.Source.Receipt.read receipt scope usage standard specification = .ok required → receipt.scope = scope ∧ receipt.usage = usage ∧ receipt.standard = standard ∧ receipt.specification = specification ∧ receipt.required = some required
) :=
CWE.CallerSpecification.Source.receipt_read_preserves_exact_identity

end VulnologyTests.Proofs.CallerSpecificationSource
