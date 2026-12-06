import VulnologyTests.Assert
import Vulnology.Mod.SpecialElementValidity

namespace VulnologyTests.Rejections.SpecialElementValidity

-- invalid-special-valid-syntax-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ImproperInvalidSpecialElementHandling (model raw 2) [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.invalid_record_use

-- invalid-special-no-user-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ImproperInvalidSpecialElementHandling noUserControl [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.invalid_record_use

-- invalid-special-other-wire-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ImproperInvalidSpecialElementHandling invalidOtherWire [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.invalid_record_use

-- invalid-special-other-outcome-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ImproperInvalidSpecialElementHandling invalidOtherOutcome [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.invalid_record_use

-- invalid-special-quoted-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ImproperInvalidSpecialElementHandling (model quoted 1) [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.invalid_record_use

-- invalid-special-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.NeutralizationExamples CWE.SpecialElementValidityExamples in ¬ ImproperInvalidSpecialElementHandling (model raw 1) [7, 0, 8]
) :=
CWE.SpecialElementValidityExamples.quoted_all_grammars_safe [7, 0, 8] 1

end VulnologyTests.Rejections.SpecialElementValidity
