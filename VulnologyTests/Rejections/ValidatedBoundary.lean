import VulnologyTests.Assert
import Vulnology.Mod.ValidatedBoundary

namespace VulnologyTests.Rejections.ValidatedBoundary

-- validated-missing-gate-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.ValidatedBoundaryExamples in ∀ input, ¬ ImproperNeutralization (flow raw) input
) :=
CWE.ValidatedBoundaryExamples.validated_filter_is_safe

-- validated-insufficient-property-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.ValidatedBoundaryExamples in ∀ input, ¬ ImproperNeutralization lengthBoundedFlow input
) :=
CWE.ValidatedBoundaryExamples.validated_filter_is_safe

-- encoded-check-completeness-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.ValidatedBoundaryExamples in ∀ input, ¬ ImproperInputValidation missingValidation input
) :=
by
  intro input
  exact CWE.correctValidation_excludes_improperInputValidation (CWE.ValidatedBoundaryExamples.validator_correct input)

end VulnologyTests.Rejections.ValidatedBoundary
