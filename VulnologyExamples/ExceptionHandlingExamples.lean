import Vulnology.Mod.ExceptionalHandling
import Vulnology.Mod.ExceptionDispatch
import Vulnology.CWE.ExceptionHandling

/-! Executable exception dispatch. The outer Option records catch selection;
the inner Option records a handler action. Uncaught and caught-with-no-action
therefore remain distinct. No external language runtime is assumed. -/
namespace CWE.ExceptionExamples

inductive Error where
  | denied
  | missing
  deriving DecidableEq

inductive Response where
  | stop
  | retry
  | continueWork
  deriving DecidableEq

def safeResponse : Error → Response
  | .denied => .stop
  | .missing => .retry

abbrev Handler := Error → Option (Option Response)

def repaired (error : Error) : Option (Option Response) := some (some (safeResponse error))

def uncaught (_ : Error) : Option (Option Response) := none

def swallowed (_ : Error) : Option (Option Response) := some none

def wrongResponse (_ : Error) : Option (Option Response) := some (some .continueWork)

def dispatch : List (Error × Option Response) → Handler
  | [], _ => none
  | (kind, response) :: rest, error => if kind = error then some response else dispatch rest error

abbrev exceptions (handler : Handler) : ExceptionDispatch (Option Error) Error where
  inScope := fun _ => True
  thrown := id
  caught := fun call error => call = some error ∧ ∃ response, handler error = some response

abbrev handling (handler : Handler) : ExceptionalConditionHandling (Option Error) Error Response where
  inScope := fun _ => True
  reached := fun _ => True
  unusual := fun _ _ => True
  holds := fun call error => call = some error
  responded := fun _ error response => response = (handler error).join
  intended := fun _ error response => response = some (safeResponse error)

abbrev management (handler : Handler) : ExceptionalConditionManagement (Option Error) Error Response where
  handling := handling handler
  anticipated := fun _ error => handler error = some (some (safeResponse error))

abbrev detection (handler : Handler) : DetectedErrorHandling (Option Error) Error Response where
  handling := handling handler
  isError := fun _ _ => True
  detected := fun call error => (exceptions handler).caught call error

theorem repaired_catches (call) : ¬ UncaughtException (exceptions repaired) call := by
  apply caughtExceptions_exclude_uncaughtException
  intro error thrown
  exact ⟨thrown, some (safeResponse error), rfl⟩

theorem repaired_responses (call) : ¬ ImproperExceptionalConditionHandling (handling repaired) call := by
  apply correctResponses_exclude_exceptionalHandlingFailure
  intro error response _ responded
  exact responded

theorem repaired_prepared (call) : ¬ ImproperExceptionalConditionManagement (management repaired) call := by
  apply preparedConditions_exclude_exceptionalManagementFailure
  intro error _
  exact ⟨rfl, fun _ _ responded => responded⟩

theorem repaired_acts (call) : ¬ DetectedErrorWithoutAction (detection repaired) call := by
  rintro ⟨_, _, error, _, _, _, absent, _⟩
  cases absent

theorem thrown_uncaught : UncaughtException (exceptions uncaught) (some .denied) := by
  refine ⟨trivial, .denied, rfl, ?_⟩
  rintro ⟨_, _, impossible⟩
  cases impossible

theorem thrown_unhandled : ImproperExceptionalConditionHandling (handling uncaught) (some .denied) :=
  ⟨trivial, trivial, .denied, none, trivial, rfl, rfl, by decide⟩

theorem swallowed_is_caught : ¬ UncaughtException (exceptions swallowed) (some .denied) := by
  apply caughtExceptions_exclude_uncaughtException
  intro error thrown
  exact ⟨thrown, none, rfl⟩

theorem swallowed_has_no_action : DetectedErrorWithoutAction (detection swallowed) (some .denied) :=
  ⟨trivial, trivial, .denied, rfl, trivial, ⟨rfl, none, rfl⟩, rfl, by decide⟩

theorem swallowed_is_improper_handling :
    ImproperExceptionalConditionHandling (handling swallowed) (some .denied) :=
  detectedErrorWithoutAction_implies_exceptionalHandlingFailure swallowed_has_no_action (fun _ _ _ => trivial)

theorem swallowed_is_improper_management :
    ImproperExceptionalConditionManagement (management swallowed) (some .denied) :=
  improperExceptionalHandling_implies_improperExceptionalManagement swallowed_is_improper_handling

theorem wrong_action_is_improper_handling :
    ImproperExceptionalConditionHandling (handling wrongResponse) (some .denied) :=
  ⟨trivial, trivial, .denied, some .continueWork, trivial, rfl, rfl, by decide⟩

theorem wrong_action_is_not_absence : ¬ DetectedErrorWithoutAction (detection wrongResponse) (some .denied) := by
  rintro ⟨_, _, _, _, _, _, absent, _⟩
  cases absent

theorem no_throw_no_catch_defect (handler) : ¬ UncaughtException (exceptions handler) none := by
  rintro ⟨_, _, impossible, _⟩
  cases impossible

theorem no_throw_no_handling_defect (handler) :
    ¬ ImproperExceptionalConditionHandling (handling handler) none := by
  rintro ⟨_, _, _, _, _, impossible, _⟩
  cases impossible

theorem anticipation_can_fail_before_throw :
    ImproperExceptionalConditionManagement (management uncaught) none := by
  refine ⟨trivial, trivial, .denied, trivial, ?_⟩
  rintro ⟨impossible, _⟩
  cases impossible

theorem uncaught_was_not_detected : ¬ DetectedErrorWithoutAction (detection uncaught) (some .denied) := by
  rintro ⟨_, _, _, _, _, ⟨_, _, impossible⟩, _⟩
  cases impossible

theorem unobserved_action_is_not_absent :
    ¬ DetectedErrorWithoutAction
      { detection swallowed with handling := { handling swallowed with responded := fun _ _ _ => False } }
      (some .denied) := by
  rintro ⟨_, _, _, _, _, _, impossible, _⟩
  exact impossible

theorem permitted_noop_is_not_defective :
    ¬ DetectedErrorWithoutAction
      { detection swallowed with handling := { handling swallowed with intended := fun _ _ _ => True } }
      (some .denied) := by
  rintro ⟨_, _, _, _, _, _, _, wrong⟩
  exact wrong trivial

theorem caller_catches_after_nonmatching_frame :
    ¬ UncaughtException (exceptions (dispatch [(.denied, some .stop), (.missing, some .retry)])) (some .missing) := by
  apply caughtExceptions_exclude_uncaughtException
  intro error thrown
  have equal : Error.missing = error := Option.some.inj thrown
  subst error
  exact ⟨rfl, some .retry, rfl⟩

theorem nonmatching_frame_does_not_catch :
    UncaughtException (exceptions (dispatch [(.denied, some .stop)])) (some .missing) := by
  refine ⟨trivial, .missing, rfl, ?_⟩
  rintro ⟨_, _, impossible⟩
  cases impossible

end CWE.ExceptionExamples
