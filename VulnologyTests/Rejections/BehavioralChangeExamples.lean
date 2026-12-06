import VulnologyTests.Assert
import VulnologyExamples.BehavioralChangeExamples

namespace VulnologyTests.Rejections.BehavioralChangeExamples

-- 439-reject-known-manageable-change-as-witness
expect_proof_error
example : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in assess input (some { receipt with known := some true }) = .ok true
) :=
by rfl

-- 439-reject-unknown-knowledge-as-negative-observation
expect_proof_error
example : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in assess input (some { receipt with known := none }) = .ok true
) :=
by rfl

-- 439-reject-unknown-manageability-as-safe
expect_proof_error
example : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in assess input (some { receipt with manageable := none }) = .ok false
) :=
by rfl

-- 439-reject-absent-receipt-as-safe
expect_proof_error
example : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in assess input none = .ok false
) :=
by rfl

-- 439-reject-other-partner-as-safe
expect_proof_error
example : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in assess input (some { receipt with partner := "other" }) = .ok false
) :=
by rfl

-- 439-reject-same-entity-as-witness
expect_proof_error
example : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in BehavioralChangeInNewVersionOrEnvironment { evidence with approval := { evidence.approval with partner := "service" } }.model ()
) :=
by apply (CWE.BehavioralChange.Source.evidence_violation_iff _).mpr; decide

-- 439-reject-same-behavior-as-witness
expect_proof_error
example : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in BehavioralChangeInNewVersionOrEnvironment { evidence with final := evidence.initial }.model ()
) :=
by apply (CWE.BehavioralChange.Source.evidence_violation_iff _).mpr; decide

-- 439-reject-different-samples-as-relation-change
expect_proof_error
example : (
open CWE CWE.BehavioralChange.Source CWE.BehavioralChangeExamples in BehaviorDifference.Changed (fun (_ : Unit) (outcome : Nat) => outcome = 0 ∨ outcome = 1) (fun (_ : Unit) (outcome : Nat) => outcome = 0 ∨ outcome = 1)
) :=
by exact ⟨(), 0, Or.inl ⟨Or.inl rfl, by decide⟩⟩

end VulnologyTests.Rejections.BehavioralChangeExamples
