import Vulnology.Mod.ExceptionHandling
import Vulnology.CWE.ExceptionalManagementCheck

namespace CWE.ExceptionCheckExamples

open ExceptionExamples

abbrev checks (handler : Handler) : ExceptionalConditionCheck (Option Error) Error where
  toExceptionalConditions := (handling handler).toExceptionalConditions
  required := fun _ _ => True
  check := fun call error => some (decide (call = some error))

theorem detected_but_wrongly_handled :
    Decision.Correct ((checks wrongResponse).holds (some .denied) .denied)
      ((checks wrongResponse).check (some .denied) .denied) ∧
        ImproperExceptionalConditionHandling (handling wrongResponse) (some .denied) :=
  ⟨Decision.correct_decide _, wrong_action_is_improper_handling⟩

abbrev missingChecks : ExceptionalConditionCheck (Option Error) Error :=
  { checks repaired with check := fun _ _ => none }

abbrev missingAnticipation : ExceptionalConditionManagement (Option Error) Error Response where
  handling := handling repaired
  anticipated := fun call error => Decision.Correct (missingChecks.holds call error) (missingChecks.check call error)

theorem missing_check_binds_to_anticipation :
    ImproperExceptionalConditionManagement missingAnticipation none := by
  apply improperExceptionalCheck_implies_improperExceptionalManagement (checks := missingChecks) rfl
  · intro _ anticipated _
    exact anticipated
  · exact ⟨trivial, trivial, .denied, trivial, trivial, Decision.absent_not_correct _⟩

theorem required_catch_promotes :
    ImproperExceptionalConditionHandling
      ((exceptions uncaught).handling (fun _ _ => True) (fun _ _ => True)) (some .denied) :=
  uncaughtException_implies_requiredCatchHandlingFailure thrown_uncaught (fun _ _ => trivial) (fun _ _ => trivial)

theorem permitted_propagation_has_no_catch_policy_failure (call) :
    ¬ ImproperExceptionalConditionHandling
      ((exceptions uncaught).handling (fun _ _ => True) (fun _ _ => False)) call := by
  rintro ⟨_, _, _, _, _, _, _, wrong⟩
  exact wrong (Or.inl id)

end CWE.ExceptionCheckExamples
