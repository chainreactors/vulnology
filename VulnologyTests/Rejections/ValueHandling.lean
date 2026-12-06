import VulnologyTests.Assert
import Vulnology.Mod.ValueHandling

namespace VulnologyTests.Rejections.ValueHandling

-- value-handling-absent-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in ImproperMissingValueHandling (model repaired) absent
) :=
CWE.ValueHandlingExamples.absent_value

-- value-handling-empty-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in ImproperMissingValueHandling (model repaired) empty
) :=
CWE.ValueHandlingExamples.empty_value

-- value-handling-blank-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in ImproperMissingValueHandling (model repaired) blank
) :=
CWE.ValueHandlingExamples.blank_value

-- value-handling-null-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in ImproperMissingValueHandling (model repaired) nullValue
) :=
CWE.ValueHandlingExamples.null_value

-- value-handling-extra-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in ImproperExtraValueHandling (model repaired) extra
) :=
CWE.ValueHandlingExamples.extra_values

-- value-handling-unsupported-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in ImproperUndefinedValueHandling (model repaired) unsupported
) :=
CWE.ValueHandlingExamples.unsupported_value

-- value-handling-repeated-extra-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in ImproperExtraValueHandling (model repaired) repeatedExtra
) :=
CWE.ValueHandlingExamples.duplicate_evidence_does_not_hide_extra

-- value-handling-valid-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in ImproperValueHandling unchecked valid
) :=
CWE.ValueHandlingExamples.absent_value

-- value-handling-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in ¬ ImproperValueHandling unchecked extra
) :=
CWE.ValueHandlingExamples.repaired_all_safe CWE.ValueHandlingExamples.extra

-- value-handling-optional-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in optional.Missing absent [absent]
) :=
CWE.ValueHandlingExamples.optional_value_not_missing

-- value-handling-no-name-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in unchecked.Missing absent []
) :=
CWE.ValueHandlingExamples.missing_name_not_missing_value CWE.ValueHandlingExamples.absent

-- value-handling-repeated-position-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in unchecked.Extra repeatedEvidence [repeatedEvidence]
) :=
CWE.ValueHandlingExamples.repeated_position_not_extra

-- value-handling-unknown-name-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in unchecked.Undefined unknownName [unknownName]
) :=
CWE.ValueHandlingExamples.unknown_name_not_unsupported_value

-- value-handling-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.ValueHandlingExamples in ImproperMissingValueHandling unobserved absent
) :=
CWE.ValueHandlingExamples.absent_value

end VulnologyTests.Rejections.ValueHandling
