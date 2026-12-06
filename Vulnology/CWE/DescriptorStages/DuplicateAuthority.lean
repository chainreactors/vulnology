import Vulnology.CWE.DescriptorScenarios

/-! Generated full command results and ordinary kernel equations. Regenerate
through native/generators/descriptor-stage-generator.py. Compiled evaluation
proposes candidates only and adds no axiom. -/
namespace CWE.DescriptorStages
open CWE.DescriptorRuntime CWE.DescriptorReplayEvidence
theorem duplicateAuthority_prepare : prepare CWE.DescriptorExamples.duplicateAuthorityRequest = .error (CWE.DescriptorRuntime.Failure.ambiguousAuthority) := rfl
def duplicateAuthority_value : Evaluation := ⟨CWE.DescriptorExamples.duplicateAuthorityRequest,.error (CWE.DescriptorRuntime.Failure.ambiguousAuthority),some (CWE.DescriptorRuntime.Failure.ambiguousAuthority)⟩
theorem duplicateAuthority_evaluate : evaluate CWE.DescriptorExamples.duplicateAuthorityRequest = duplicateAuthority_value := by
  simp only [evaluate,duplicateAuthority_prepare]
  rfl

end CWE.DescriptorStages
