import VulnologyExamples.AccessGranularityExamples

namespace VulnologyTests.Proofs.AccessGranularityExamples

theorem case_1220_closed_switch_without_284 : (
open CWE CWE.GranularityExamples in InsufficientAccessControlGranularity (singleSwitch false) split ∧ ∀ r, ¬ ImproperAccessControl ((singleSwitch false).access ⟨(), fun _ => false = true⟩ (· = false) (fun _ => False)) r
) :=
@CWE.GranularityExamples.closed_switch_without_284

theorem case_1220_open_switch_specification_failure : (
open CWE CWE.GranularityExamples in InsufficientAccessControlGranularity (singleSwitch true) split ∧ SpecificationFailure ((singleSwitch true).access ⟨(), fun _ => true = true⟩ (· = false) (fun _ => False)) true
) :=
@CWE.GranularityExamples.open_switch_specifies_forbidden_access

theorem case_1220_joint_layouts : (
open CWE CWE.GranularityExamples in (∀ r, joint.grant r → ∃ s, (AccessDistinction.pair r 2).RealizedBy (layouts.permits s)) ∧ InsufficientAccessControlGranularity layouts joint
) :=
@CWE.GranularityExamples.separate_layouts_do_not_realize_joint_policy

end VulnologyTests.Proofs.AccessGranularityExamples
