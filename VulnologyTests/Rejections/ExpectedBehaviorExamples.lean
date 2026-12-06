import VulnologyTests.Assert
import VulnologyExamples.ExpectedBehaviorExamples

namespace VulnologyTests.Rejections.ExpectedBehaviorExamples

-- 440-reject-source-conformance-as-violation
expect_proof_error
example : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in assess report { input with specification := some (specification "blue") } = .ok true
) :=
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in by set_option maxRecDepth 2048 in rfl

-- 440-reject-source-deviation-as-safe
expect_proof_error
example : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in assess report input = .ok false
) :=
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in by set_option maxRecDepth 2048 in rfl

-- 440-reject-unknown-specification-as-safe
expect_proof_error
example : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in assess report { input with specification := none } = .ok false
) :=
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in by set_option maxRecDepth 2048 in rfl

-- 440-reject-empty-declaration-as-safe
expect_proof_error
example : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in assess { report with declaration := ⟨0, 0⟩ } input = .ok false
) :=
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in by set_option maxRecDepth 2048 in rfl

-- 440-reject-other-report-revision-as-safe
expect_proof_error
example : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in assess { report with source_sha256 := "other" } input = .ok false
) :=
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in by set_option maxRecDepth 2048 in rfl

end VulnologyTests.Rejections.ExpectedBehaviorExamples
