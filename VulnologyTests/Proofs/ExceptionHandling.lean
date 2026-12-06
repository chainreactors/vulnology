import Vulnology.Mod.ExceptionHandling

namespace VulnologyTests.Proofs.ExceptionHandling

theorem exception_repaired_catches : (
open CWE CWE.ExceptionExamples in ∀ call, ¬ UncaughtException (exceptions repaired) call
) :=
CWE.ExceptionExamples.repaired_catches

theorem exception_repaired_responses : (
open CWE CWE.ExceptionExamples in ∀ call, ¬ ImproperExceptionalConditionHandling (handling repaired) call
) :=
CWE.ExceptionExamples.repaired_responses

theorem exception_repaired_prepared : (
open CWE CWE.ExceptionExamples in ∀ call, ¬ ImproperExceptionalConditionManagement (management repaired) call
) :=
CWE.ExceptionExamples.repaired_prepared

theorem exception_repaired_acts : (
open CWE CWE.ExceptionExamples in ∀ call, ¬ DetectedErrorWithoutAction (detection repaired) call
) :=
CWE.ExceptionExamples.repaired_acts

theorem exception_thrown_uncaught : (
open CWE CWE.ExceptionExamples in UncaughtException (exceptions uncaught) (some .denied)
) :=
CWE.ExceptionExamples.thrown_uncaught

theorem exception_thrown_unhandled : (
open CWE CWE.ExceptionExamples in ImproperExceptionalConditionHandling (handling uncaught) (some .denied)
) :=
CWE.ExceptionExamples.thrown_unhandled

theorem exception_swallowed_caught : (
open CWE CWE.ExceptionExamples in ¬ UncaughtException (exceptions swallowed) (some .denied)
) :=
CWE.ExceptionExamples.swallowed_is_caught

theorem exception_swallowed_no_action : (
open CWE CWE.ExceptionExamples in DetectedErrorWithoutAction (detection swallowed) (some .denied)
) :=
CWE.ExceptionExamples.swallowed_has_no_action

theorem exception_swallowed_improper_handling : (
open CWE CWE.ExceptionExamples in ImproperExceptionalConditionHandling (handling swallowed) (some .denied)
) :=
CWE.ExceptionExamples.swallowed_is_improper_handling

theorem exception_swallowed_improper_management : (
open CWE CWE.ExceptionExamples in ImproperExceptionalConditionManagement (management swallowed) (some .denied)
) :=
CWE.ExceptionExamples.swallowed_is_improper_management

theorem exception_wrong_action : (
open CWE CWE.ExceptionExamples in ImproperExceptionalConditionHandling (handling wrongResponse) (some .denied)
) :=
CWE.ExceptionExamples.wrong_action_is_improper_handling

theorem exception_action_not_absence : (
open CWE CWE.ExceptionExamples in ¬ DetectedErrorWithoutAction (detection wrongResponse) (some .denied)
) :=
CWE.ExceptionExamples.wrong_action_is_not_absence

theorem exception_no_throw_catch : (
open CWE CWE.ExceptionExamples in ∀ handler, ¬ UncaughtException (exceptions handler) none
) :=
CWE.ExceptionExamples.no_throw_no_catch_defect

theorem exception_no_throw_handling : (
open CWE CWE.ExceptionExamples in ∀ handler, ¬ ImproperExceptionalConditionHandling (handling handler) none
) :=
CWE.ExceptionExamples.no_throw_no_handling_defect

theorem exception_anticipation_before_throw : (
open CWE CWE.ExceptionExamples in ImproperExceptionalConditionManagement (management uncaught) none
) :=
CWE.ExceptionExamples.anticipation_can_fail_before_throw

theorem exception_uncaught_undetected : (
open CWE CWE.ExceptionExamples in ¬ DetectedErrorWithoutAction (detection uncaught) (some .denied)
) :=
CWE.ExceptionExamples.uncaught_was_not_detected

theorem exception_no_observation_not_absence : (
open CWE CWE.ExceptionExamples in ¬ DetectedErrorWithoutAction { detection swallowed with handling := { handling swallowed with responded := fun _ _ _ => False } } (some .denied)
) :=
CWE.ExceptionExamples.unobserved_action_is_not_absent

theorem exception_permitted_noop : (
open CWE CWE.ExceptionExamples in ¬ DetectedErrorWithoutAction { detection swallowed with handling := { handling swallowed with intended := fun _ _ _ => True } } (some .denied)
) :=
CWE.ExceptionExamples.permitted_noop_is_not_defective

theorem exception_caller_catches : (
open CWE CWE.ExceptionExamples in ¬ UncaughtException (exceptions (dispatch [(.denied, some .stop), (.missing, some .retry)])) (some .missing)
) :=
CWE.ExceptionExamples.caller_catches_after_nonmatching_frame

theorem exception_nonmatching_handler : (
open CWE CWE.ExceptionExamples in UncaughtException (exceptions (dispatch [(.denied, some .stop)])) (some .missing)
) :=
CWE.ExceptionExamples.nonmatching_frame_does_not_catch

theorem case_248_to_755_refinement : (
open CWE in ∀ {Call : Type} {Exception : Type}
  {m : ExceptionDispatch Call Exception} {unusual required : Call → Exception → Prop} {call : Call},
  UncaughtException m call →
    (∀ (exception : Exception), m.thrown call = Option.some exception → unusual call exception) →
      (∀ (exception : Exception), m.thrown call = Option.some exception → required call exception) →
        ImproperExceptionalConditionHandling (m.handling unusual required) call
) :=
@CWE.uncaughtException_implies_requiredCatchHandlingFailure

end VulnologyTests.Proofs.ExceptionHandling
