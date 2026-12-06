import VulnologyExamples.TechnicalDocumentationExamples

namespace VulnologyTests.Proofs.TechnicalDocumentationExamples

theorem case_1059_requires_observed_in_scope_evidence : (
¬ CWE.InsufficientTechnicalDocumentation CWE.TechnicalDocumentation.Examples.standard CWE.TechnicalDocumentation.Examples.other
) :=
by decide

theorem case_1053_requires_observed_in_scope_evidence : (
¬ CWE.MissingDocumentationForDesign CWE.TechnicalDocumentation.Examples.unknown
) :=
by decide

theorem case_1110_requires_observed_in_scope_evidence : (
¬ CWE.IncompleteDesignDocumentation CWE.TechnicalDocumentation.Examples.standard CWE.TechnicalDocumentation.Examples.absent
) :=
by decide

theorem case_1111_requires_observed_in_scope_evidence : (
¬ CWE.IncompleteIODocumentation CWE.TechnicalDocumentation.Examples.standard CWE.TechnicalDocumentation.Examples.absent
) :=
by decide

theorem case_1112_requires_observed_in_scope_evidence : (
¬ CWE.IncompleteDocumentationOfProgramExecution CWE.TechnicalDocumentation.Examples.standard CWE.TechnicalDocumentation.Examples.unknown
) :=
by decide

theorem case_1118_requires_observed_in_scope_evidence : (
¬ CWE.InsufficientDocumentationOfErrorHandling CWE.TechnicalDocumentation.Examples.standard CWE.TechnicalDocumentation.Examples.unknown
) :=
by decide

theorem case_1059_without_1110 : (
open CWE CWE.TechnicalDocumentation.Examples in InsufficientTechnicalDocumentation standard absent ∧ ¬ IncompleteDesignDocumentation standard absent
) :=
open CWE CWE.TechnicalDocumentation.Examples in by decide

theorem case_1059_without_1111 : (
open CWE CWE.TechnicalDocumentation.Examples in InsufficientTechnicalDocumentation standard absent ∧ ¬ IncompleteIODocumentation standard absent
) :=
open CWE CWE.TechnicalDocumentation.Examples in by decide

theorem case_1059_without_1112 : (
open CWE CWE.TechnicalDocumentation.Examples in InsufficientTechnicalDocumentation standard absent ∧ ¬ IncompleteDocumentationOfProgramExecution standard absent
) :=
open CWE CWE.TechnicalDocumentation.Examples in by decide

theorem case_1059_without_1118 : (
open CWE CWE.TechnicalDocumentation.Examples in InsufficientTechnicalDocumentation standard absent ∧ ¬ InsufficientDocumentationOfErrorHandling standard absent
) :=
open CWE CWE.TechnicalDocumentation.Examples in by decide

theorem case_1059_required_software_topic : (
open CWE CWE.TechnicalDocumentation in ∀ (a : Area) (topic answer scope : String), InsufficientTechnicalDocumentation ⟨scope, [⟨a, topic, [answer]⟩]⟩ ⟨scope, some true, fun _ => some []⟩
) :=
open CWE CWE.TechnicalDocumentation in fun a topic answer scope => ⟨rfl, ⟨a, topic, [answer]⟩, by simp, rfl, [], rfl, rfl⟩

theorem case_1053_no_documentation_requirement : (
open CWE CWE.TechnicalDocumentation CWE.TechnicalDocumentation.Examples in MissingDocumentationForDesign absent ∧ ¬ InsufficientTechnicalDocumentation { standard with required := [] } absent
) :=
by decide

end VulnologyTests.Proofs.TechnicalDocumentationExamples
