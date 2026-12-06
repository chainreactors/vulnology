import VulnologyTests.Assert
import VulnologyExamples.PartialStringExamples

namespace VulnologyTests.Rejections.PartialStringExamples

-- partial-string-truncation-is-full-overclaim
expect_proof_error
example : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in evaluate firstOnly differing = .compared (event [65,66] [65,67] .whole .full)
) :=
by rfl

-- partial-string-early-mismatch-matches-overclaim
expect_proof_error
example : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in (event [65,66] [67,66] .whole (.limit 1)).result = true
) :=
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in by
  change (event [65,66] [67,66] .whole (.limit 1)).result = true
  simp [event, entity, scan, Operator.next, Inspection.equal]

-- partial-string-constant-manufactures-comparison-overclaim
expect_proof_error
example : (
open CWE CWE.PartialStringRuntime CWE.PartialStringExamples in evaluate ⟨.constant true,.forgeFull⟩ differing = .compared partialEvent
) :=
by rfl

end VulnologyTests.Rejections.PartialStringExamples
