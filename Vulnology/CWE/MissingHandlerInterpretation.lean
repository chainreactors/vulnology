import Vulnology.CWE.CWE431MissingHandler
import Vulnology.Mod.ErrorHandlingPolicyRuntime
import Vulnology.Mod.ExceptionHandling

/-! Two independent existing finite semantics. The four policy sites are
returned-error handling obligations; the two exception cases use actual throws.
No bridge silently reinterprets returned values as thrown exceptions. -/
namespace CWE.MissingHandlerInterpretation
open ErrorHandlingPolicyRuntime
abbrev PolicyCase := Site × Protocol

def policyDomainComplete : Prop := ∀ event : PolicyCase, event ∈ sites

theorem policy_domain_complete : policyDomainComplete := by
  intro ⟨site, protocol⟩
  cases site <;> cases protocol <;> decide

abbrev policyBoundary : ApprovedHandlerBoundary Code PolicyCase where
  inScope := fun _ => True
  complete := fun _ => policyDomainComplete
  possible := fun _ event => event ∈ sites
  required := fun _ event => event ∈ sites

/-- Original checked lookup is retained. An ambiguous result remains unknown
provision evidence; its exact error is still present in selection/resolve. -/
def selection (code : Code) (event : PolicyCase) : Except Failure Handler :=
  CheckedInput.lookupUnique .unknownHandler .ambiguousHandler event code.handlers

def policyAvailability (code : Code) (event : PolicyCase) : Option (Option Handler) :=
  match selection code event with
  | .ok handler => some (some handler)
  | .error reason => if reason = .unknownHandler then some none else none

def policyImplementation (code : Code) : Handler → Option Bool
  | .inline _ => some true
  | .invoke definition =>
      match CheckedInput.lookupUnique Failure.unknownDefinition .ambiguousDefinition definition code.definitions with
      | .ok _ => some true
      | .error reason => if reason = .unknownDefinition then some false else none

abbrev policy : HandlerProvision Code PolicyCase Handler where
  boundary := policyBoundary
  available := policyAvailability
  implemented := policyImplementation

abbrev CatchTable := List (ExceptionExamples.Error × Option ExceptionExamples.Response)
def exceptionCases : List ExceptionExamples.Error := [.denied, .missing]
def exceptionDomainComplete : Prop := ∀ event : ExceptionExamples.Error, event ∈ exceptionCases

theorem exception_domain_complete : exceptionDomainComplete := by
  intro event
  cases event <;> decide

abbrev exceptionBoundary : ApprovedHandlerBoundary CatchTable ExceptionExamples.Error where
  inScope := fun _ => True
  complete := fun _ => exceptionDomainComplete
  possible := fun _ event => event ∈ exceptionCases
  required := fun _ event => event ∈ exceptionCases

/-- A selected catch with no response is implemented but may swallow an error.
That distinction does not certify correct action, enabled logging or safety. -/
def catchAvailability (table : CatchTable) (event : ExceptionExamples.Error) :
    Option (Option (Option ExceptionExamples.Response)) :=
  match ExceptionExamples.dispatch table event with
  | none => some none
  | some response => some (some response)

abbrev catches : HandlerProvision CatchTable ExceptionExamples.Error (Option ExceptionExamples.Response) where
  boundary := exceptionBoundary
  available := catchAvailability
  implemented := fun _ _ => some true

structure ExceptionCall where
  occurrence : Nat
  caller : Nat
  thrown : Option ExceptionExamples.Error
  stack : CatchTable
  deriving DecidableEq

abbrev exceptionDispatch : ExceptionDispatch ExceptionCall ExceptionExamples.Error where
  inScope := fun _ => True
  thrown := ExceptionCall.thrown
  caught := fun call event =>
    (ExceptionExamples.exceptions (ExceptionExamples.dispatch call.stack)).caught call.thrown event

abbrev ActualThrownMissing (call : ExceptionCall) : Prop :=
  ThrownMissingHandler catches exceptionDispatch ExceptionCall.stack call

end CWE.MissingHandlerInterpretation
