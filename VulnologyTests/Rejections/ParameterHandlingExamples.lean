import VulnologyTests.Assert
import VulnologyExamples.ParameterHandlingExamples

namespace VulnologyTests.Rejections.ParameterHandlingExamples

-- parameter-handling-missing-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in ImproperParameterHandling (model repaired) []
) :=
CWE.ParameterHandlingExamples.missing_name

-- parameter-handling-extra-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in ImproperExtraParameterHandling (model repaired) extra
) :=
CWE.ParameterHandlingExamples.extra_names

-- parameter-handling-unknown-repaired-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in ImproperUndefinedParameterHandling (model repaired) unknown
) :=
CWE.ParameterHandlingExamples.unsupported_name

-- parameter-handling-valid-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in ImproperParameterHandling unchecked valid
) :=
CWE.ParameterHandlingExamples.missing_name

-- parameter-handling-raw-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in ¬ ImproperParameterHandling unchecked extra
) :=
CWE.ParameterHandlingExamples.repaired_all_safe CWE.ParameterHandlingExamples.extra

-- parameter-handling-missing-value-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in ImproperParameterHandling unchecked missingValue
) :=
CWE.ParameterHandlingExamples.missing_name

-- parameter-handling-extra-values-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in ImproperExtraParameterHandling unchecked extraValues
) :=
CWE.ParameterHandlingExamples.extra_names

-- parameter-handling-repeated-position-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in unchecked.Extra repeatedEvidence (parameters repeatedEvidence)
) :=
by exact ⟨7, by decide, by decide⟩

-- parameter-handling-distinct-names-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in twoNames.Extra distinctNames (parameters distinctNames)
) :=
by exact ⟨7, by decide, by decide⟩

-- parameter-handling-unknown-extra-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in unchecked.Extra unknown (parameters unknown)
) :=
by exact ⟨8, by decide, by decide⟩

-- parameter-handling-no-observation-overclaim
expect_proof_error
example : (
open CWE CWE.ParameterHandlingExamples in ImproperParameterHandling unobserved []
) :=
CWE.ParameterHandlingExamples.missing_name

end VulnologyTests.Rejections.ParameterHandlingExamples
