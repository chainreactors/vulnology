import VulnologyTests.Assert
import VulnologyExamples.CodingStandardsExamples

namespace VulnologyTests.Rejections.CodingStandardsExamples

-- 710-reject-unrelated-convention-as-coding-violation
expect_proof_error
example : (
open CWE CWE.Conventions CWE.CodingStandardsExamples in ImproperAdherenceToCodingStandards (model [other])
) :=
by decide

-- 710-reject-coding-violation-as-absent
expect_proof_error
example : (
open CWE CWE.Conventions CWE.CodingStandardsExamples in ¬ ImproperAdherenceToCodingStandards (model [coding])
) :=
by decide

-- 710-reject-inspection-error-as-clean
expect_proof_error
example : (
open CWE CWE.Conventions CWE.CodingStandardsExamples in failed.check () = .ok []
) :=
by rfl

-- 710-reject-outside-scope-as-conforming
expect_proof_error
example : (
open CWE CWE.Conventions CWE.CodingStandardsExamples in outside.conforms ()
) :=
by decide

-- 710-reject-empty-policy-as-clean
expect_proof_error
example : (
open CWE CWE.Conventions CWE.CodingStandardsExamples in Text.Source.check { policy with rules := [] } file "indent" = .ok (.ok [])
) :=
by rfl

-- 710-reject-unapproved-rule-as-witness
expect_proof_error
example : (
open CWE CWE.Conventions CWE.CodingStandardsExamples in ImproperAdherenceToCodingStandards (model [])
) :=
by decide

end VulnologyTests.Rejections.CodingStandardsExamples
