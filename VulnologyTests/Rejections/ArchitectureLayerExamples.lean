import VulnologyTests.Assert
import VulnologyExamples.ArchitectureLayerExamples

namespace VulnologyTests.Rejections.ArchitectureLayerExamples

-- 1044-reject-implicit-four-layer-minimum
expect_proof_error
example : (
CWE.ArchitectureWithNumberOfHorizontalLayersOutsideOfExpectedRange CWE.ArchitectureLayerExamples.baseline CWE.ArchitectureLayerExamples.exactThree
) :=
by decide

-- 1054-reject-layer-skip-without-call
expect_proof_error
example : (
CWE.InvocationOfControlElementAtUnnecessarilyDeepHorizontalLayer CWE.ArchitectureLayerExamples.unused
) :=
by decide

-- 1092-reject-use-without-calls
expect_proof_error
example : (
CWE.UseOfSameInvokableControlElementInMultipleArchitecturalLayers CWE.ArchitectureLayerExamples.unused
) :=
by decide

end VulnologyTests.Rejections.ArchitectureLayerExamples
