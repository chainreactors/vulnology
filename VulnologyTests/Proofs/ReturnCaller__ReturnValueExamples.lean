import Vulnology.CWE.ReturnCaller
import VulnologyExamples.ReturnValueExamples

namespace VulnologyTests.Proofs.ReturnCaller__ReturnValueExamples

theorem case_253_and_573_missed_error_in_the_required_protocol : (
open CWE CWE.ReturnExamples in
  IncorrectReturnValueCheck (fromCheck wrong) (some (-1)) ∧
  ImproperFollowingOfSpecificationByCaller ((fromCheck wrong).callerContract
    (fun _ value authority => value = -1 ∧ authority = .protocol)) (some (-1))
) :=
open CWE CWE.ReturnExamples in by
  refine ⟨comparison_misses_failure, ReturnValueCheck.incorrectReturn_implies_callerViolation comparison_misses_failure ?_⟩
  intro value returned _ _
  exact ⟨.protocol, (Option.some.inj returned).symm, rfl⟩

theorem case_253_caller_requirement_governs_a_different_return_value : (
open CWE CWE.ReturnExamples in
  IncorrectReturnValueCheck (fromCheck wrong) (some (-1)) ∧
  ¬ ImproperFollowingOfSpecificationByCaller ((fromCheck wrong).callerContract
    (fun _ value authority => value = 0 ∧ authority = .protocol)) (some (-1))
) :=
open CWE CWE.ReturnExamples in by
  refine ⟨comparison_misses_failure, ?_⟩
  rintro ⟨_, _, _, value, _, _, ⟨_, zero, _⟩, ⟨returned, _⟩, _⟩
  have actual : (-1 : Int) = value := Option.some.inj returned
  exact (by decide : (-1 : Int) ≠ 0) (actual.trans zero)

end VulnologyTests.Proofs.ReturnCaller__ReturnValueExamples
