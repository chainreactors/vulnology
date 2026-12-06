import Vulnology.CWE.GeneratedRuntimeStandard

namespace VulnologyTests.Proofs.GeneratedRuntimeStandard

theorem case_1101_binding_to_development_rule : (
open CWE in ∀ {A C E Site Failure : Type} (m : GeneratedRuntime A C E) (c : C) (coding : CodingStandards.Model A Site Failure) (rule : Conventions.Rule A Site Failure), rule ∈ coding.assessment.approved → coding.isDevelopmentRule rule → (∀ a, RelianceOnRuntimeComponentInGeneratedCode m a c → rule.violated a) → RelianceOnRuntimeComponentInGeneratedCode m coding.assessment.artifact c → ImproperAdherenceToCodingStandards coding
) :=
by intro A C E S F m c coding rule approved development binding dep; exact CWE.GeneratedRuntime.coding_rule coding rule approved development binding dep

theorem case_1101_independent_rule_boundary : (
open CWE in ∃ (m : GeneratedRuntime Unit Unit Unit) (coding : CodingStandards.Model Unit Nat Unit), RelianceOnRuntimeComponentInGeneratedCode m coding.assessment.artifact () ∧ ¬ ImproperAdherenceToCodingStandards coding
) :=
CWE.GeneratedRuntime.dependency_without_prohibition

end VulnologyTests.Proofs.GeneratedRuntimeStandard
