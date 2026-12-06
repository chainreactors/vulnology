import VulnologyTests.Assert
import Vulnology.Mod.ValidationOrder

namespace VulnologyTests.Rejections.ValidationOrder

-- order-safe-filter-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ValidateBeforeFilter markerFilter filterSequence "guest".toList
) :=
CWE.ValidationOrderExamples.filtering_invalidates_precheck

-- order-rejected-filter-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ValidateBeforeFilter markerFilter filterSequence "admin".toList
) :=
CWE.ValidationOrderExamples.filtering_invalidates_precheck

-- order-rechecked-filter-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ValidateBeforeFilter markerFilter recheckedFilter "adXmin".toList
) :=
CWE.ValidationOrderExamples.filtering_invalidates_precheck

-- order-canonical-first-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ValidateBeforeCanonicalize aliasCanonicalization canonicalFirst "ADMIN".toList
) :=
CWE.ValidationOrderExamples.alias_bypasses_early_validation

-- order-filter-first-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ValidateBeforeFilter markerFilter filterFirst "adXmin".toList
) :=
CWE.ValidationOrderExamples.filtering_invalidates_precheck

-- order-early-format-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ValidateBeforeCanonicalize aliasCanonicalization earlyFormatCheck "ADMIN".toList
) :=
CWE.ValidationOrderExamples.alias_bypasses_early_validation

-- order-absent-check-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ValidateBeforeCanonicalize aliasCanonicalization absentCheck "ADMIN".toList
) :=
CWE.ValidationOrderExamples.alias_bypasses_early_validation

-- order-rechecked-canonical-overclaim
expect_proof_error
example : (
open CWE CWE.TransformationExamples CWE.ValidationOrderExamples in ValidateBeforeCanonicalize aliasCanonicalization effectiveRecheck "ADMIN".toList
) :=
CWE.ValidationOrderExamples.alias_bypasses_early_validation

end VulnologyTests.Rejections.ValidationOrder
