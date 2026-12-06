import VulnologyTests.Assert
import VulnologyExamples.ReferenceCountConsequenceExamples

namespace VulnologyTests.Rejections.ReferenceCountConsequenceExamples

-- reference-count-reject-zero-as-release
expect_proof_error
example : (
open CWE CWE.ReferenceCountExamples in OperationAfterRelease countOnly 1 1
) :=
by exact ⟨rfl, ⟨rfl, rfl⟩, 0, Nat.zero_lt_succ 0, Or.inl True.intro⟩

-- reference-count-reject-excess-as-leak
expect_proof_error
example : (
open CWE CWE.ReferenceCountExamples in MissingResourceRelease noReleaseDue 1 1
) :=
by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · change False
    exact True.intro
  · exact ⟨0, Or.inl (Nat.zero_lt_succ 0), rfl, rfl⟩
  · refine ⟨0, Nat.zero_lt_succ 0, ?_⟩
    change False
    exact True.intro
  · rintro ⟨_, _, released⟩
    exact released

end VulnologyTests.Rejections.ReferenceCountConsequenceExamples
