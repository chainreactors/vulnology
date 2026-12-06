import Vulnology.CWE.MissingHandlerInterpretation
import VulnologyExamples.ErrorHandlingPolicyExamples

namespace CWE.MissingHandlerExamples
open ErrorHandlingPolicyRuntime MissingHandlerInterpretation

abbrev originalCode := ErrorHandlingPolicyExamples.code
abbrev host := ErrorHandlingPolicyExamples.environment
abbrev originalRequest := ErrorHandlingPolicyExamples.request ErrorHandlingPolicyExamples.failureInput
abbrev key : PolicyCase := (.calculation, .http)
def missingBinding : Code := { originalCode with handlers := originalCode.handlers.tail }
def missingDefinition : Code := { originalCode with definitions := originalCode.definitions.tail }
def ambiguousBinding : Code := { originalCode with handlers := (key, .invoke 0) :: originalCode.handlers }
def ambiguousDefinition : Code := { originalCode with definitions := (0, []) :: originalCode.definitions }
def emptyInline : Code := { originalCode with handlers := (key, .inline []) :: originalCode.handlers.tail }
def emptyDefinition : Code := { originalCode with definitions := (0, []) :: originalCode.definitions.tail }
def noLogging : Code := { originalCode with definitions := (0, [.finish]) :: originalCode.definitions.tail }
def lateError : Code := { originalCode with definitions :=
  (0, [.log (.literal 4), .unsupported, .status 500, .finish]) :: originalCode.definitions.tail }
def safeCatches : CatchTable := [(.denied, some .stop), (.missing, some .retry)]
def partialCatches : CatchTable := [(.denied, some .stop)]
def noActionCatches : CatchTable := [(.denied, none), (.missing, none)]
def wrongActionCatches : CatchTable := [(.denied, some .continueWork), (.missing, some .continueWork)]
def missingCall : ExceptionCall := ⟨11, 7, some .missing, partialCatches⟩
def noThrowCall : ExceptionCall := { missingCall with thrown := none }
def outerCatchCall : ExceptionCall := { missingCall with stack := partialCatches ++ [(.missing, some .retry)] }

theorem original_policy_has_positive_full_domain_provision :
    ProvidedAllRequired policy originalCode := by
  refine ⟨trivial, policy_domain_complete, ⟨key, by decide, by decide⟩, ?_⟩
  intro ⟨site, protocol⟩ _ _
  cases site <;> cases protocol
  · exact ⟨.invoke 0, rfl, rfl⟩
  · exact ⟨.invoke 2, rfl, rfl⟩
  · exact ⟨.invoke 1, rfl, rfl⟩
  · exact ⟨.invoke 3, rfl, rfl⟩

theorem original_policy_excludes_missing_handler :
    ¬ MissingHandler policy originalCode :=
  providedAllRequired_excludes_missingHandler original_policy_has_positive_full_domain_provision

theorem missing_binding_is_known_unavailable :
    MissingHandlerAt policy missingBinding key :=
  ⟨trivial, by decide, by decide, Or.inl rfl⟩

theorem missing_definition_is_selected_but_unimplemented :
    MissingHandlerAt policy missingDefinition key :=
  ⟨trivial, by decide, by decide, Or.inr ⟨.invoke 0, rfl, rfl⟩⟩

theorem missing_binding_establishes_431 : MissingHandler policy missingBinding :=
  ⟨key, missing_binding_is_known_unavailable⟩

theorem missing_definition_establishes_431 : MissingHandler policy missingDefinition :=
  ⟨key, missing_definition_is_selected_but_unimplemented⟩

theorem ambiguous_binding_retains_exact_error_and_unknown_evidence :
    selection ambiguousBinding key = .error .ambiguousHandler ∧
    policy.available ambiguousBinding key = none ∧
    resolve ambiguousBinding key.1 key.2 = .error .ambiguousHandler := ⟨rfl, rfl, rfl⟩

theorem ambiguous_definition_retains_exact_error_and_unknown_evidence :
    policy.available ambiguousDefinition key = some (some (.invoke 0)) ∧
    policy.implemented ambiguousDefinition (.invoke 0) = none ∧
    resolve ambiguousDefinition key.1 key.2 = .error .ambiguousDefinition := ⟨rfl, rfl, rfl⟩

theorem present_empty_inline_is_implemented_not_automatic_safety :
    policy.available emptyInline key = some (some (.inline [])) ∧
    policy.implemented emptyInline (.inline []) = some true ∧
    (evaluate emptyInline (some host) originalRequest (initial (some 30))).failure = some .unterminatedHandler := ⟨rfl, rfl, rfl⟩

theorem present_empty_definition_is_implemented_not_automatic_safety :
    policy.implemented emptyDefinition (.invoke 0) = some true ∧
    (evaluate emptyDefinition (some host) originalRequest (initial (some 30))).failure = some .unterminatedHandler := ⟨rfl, rfl⟩

theorem omitted_logging_is_not_missing_implementation :
    policy.implemented noLogging (.invoke 0) = some true ∧
    (evaluate noLogging (some host) originalRequest (initial (some 30))).logs = [] ∧
    (evaluate noLogging (some host) originalRequest (initial (some 30))).responses.length = 1 := ⟨rfl, rfl, rfl⟩

theorem log_only_handler_can_still_fail_to_report_error :
    policy.implemented ErrorHandlingPolicyExamples.badCode (.invoke 0) = some true ∧
    MissingReportOfErrorCondition
      (producerModel (ErrorHandlingPolicyExamples.captured ErrorHandlingPolicyExamples.badCode)) 0 :=
  ⟨rfl, ErrorHandlingPolicyExamples.actual_log_only_catch_returns_known_200_without_failure_signal⟩

theorem missing_binding_preserves_real_operation_and_exact_diagnostic :
    (evaluate missingBinding (some host) originalRequest (initial (some 30))).executions =
      [ErrorHandlingPolicyExamples.execution] ∧
    (evaluate missingBinding (some host) originalRequest (initial (some 30))).failure = some .unknownHandler ∧
    (evaluate missingBinding (some host) originalRequest (initial (some 30))).trace =
      [.attempt 1 originalRequest.input, .performed ErrorHandlingPolicyExamples.execution,
       .identified 0, .error .unknownHandler] := ⟨rfl, rfl, rfl⟩

theorem missing_definition_preserves_real_operation_and_exact_diagnostic :
    (evaluate missingDefinition (some host) originalRequest (initial (some 30))).executions =
      [ErrorHandlingPolicyExamples.execution] ∧
    (evaluate missingDefinition (some host) originalRequest (initial (some 30))).failure = some .unknownDefinition := ⟨rfl, rfl⟩

theorem late_error_preserves_log_partial_effect_and_unexecuted_body_suffix :
    (evaluate lateError (some host) originalRequest (initial (some 30))).logs = [(0, [4])] ∧
    (evaluate lateError (some host) originalRequest (initial (some 30))).remainingCells = some 29 ∧
    (evaluate lateError (some host) originalRequest (initial (some 30))).failure = some .unsupported ∧
    (evaluate lateError (some host) originalRequest (initial (some 30))).responses = [] ∧
    resolve lateError key.1 key.2 = .ok [.log (.literal 4), .unsupported, .status 500, .finish] := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem missing_environment_is_exact_not_default_host :
    (evaluate originalCode none originalRequest (initial (some 30))).failure = some .unknownEnvironment ∧
    (evaluate originalCode none originalRequest (initial (some 30))).executions = [] := ⟨rfl, rfl⟩

theorem missing_input_is_exact_not_default_request :
    (evaluate originalCode (some host) { originalRequest with input := none } (initial (some 30))).failure = some .unknownInput := rfl

theorem two_existing_catches_have_positive_full_domain_provision
    (denied missing : Option ExceptionExamples.Response) :
    ProvidedAllRequired catches [(.denied, denied), (.missing, missing)] := by
  refine ⟨trivial, exception_domain_complete,
    ⟨.denied, by change ExceptionExamples.Error.denied ∈ exceptionCases; decide,
      by change ExceptionExamples.Error.denied ∈ exceptionCases; decide⟩, ?_⟩
  intro event _ _
  cases event
  · exact ⟨denied, rfl, rfl⟩
  · exact ⟨missing, rfl, rfl⟩

theorem original_catches_exclude_missing_handler :
    ¬ MissingHandler catches safeCatches :=
  providedAllRequired_excludes_missingHandler (two_existing_catches_have_positive_full_domain_provision _ _)

theorem missing_specific_catch_is_static_missing :
    MissingHandler catches partialCatches :=
  ⟨.missing, trivial, by decide, by decide, Or.inl rfl⟩

theorem actual_throw_and_missing_same_catch_is_extended_witness :
    ActualThrownMissing missingCall := by
  refine ⟨trivial, .missing, rfl,
    ⟨trivial, by decide, by decide, Or.inl rfl⟩, ?_⟩
  rintro ⟨_, _, impossible⟩
  cases impossible

theorem static_missing_without_throw_is_not_actual_uncaught_throw :
    MissingHandler catches noThrowCall.stack ∧ ¬ ActualThrownMissing noThrowCall := by
  refine ⟨missing_specific_catch_is_static_missing, ?_⟩
  rintro ⟨_, _, impossible, _⟩
  cases impossible

theorem outer_caller_catch_counts_at_complete_boundary :
    ¬ ActualThrownMissing outerCatchCall := by
  rintro ⟨_, event, thrown, _, uncaught⟩
  have same : ExceptionExamples.Error.missing = event := Option.some.inj thrown
  subst event
  exact uncaught ⟨rfl, some .retry, rfl⟩

theorem swallowed_error_is_caught_but_has_no_action :
    ¬ MissingHandler catches noActionCatches ∧
    DetectedErrorWithoutAction (ExceptionExamples.detection (ExceptionExamples.dispatch noActionCatches)) (some .denied) := by
  refine ⟨providedAllRequired_excludes_missingHandler (two_existing_catches_have_positive_full_domain_provision _ _), ?_⟩
  exact ⟨trivial, trivial, .denied, rfl, trivial, ⟨rfl, none, rfl⟩, rfl, by decide⟩

theorem wrong_action_is_present_but_improper_handling :
    ¬ MissingHandler catches wrongActionCatches ∧
    ImproperExceptionalConditionHandling (ExceptionExamples.handling (ExceptionExamples.dispatch wrongActionCatches)) (some .denied) := by
  refine ⟨providedAllRequired_excludes_missingHandler (two_existing_catches_have_positive_full_domain_provision _ _), ?_⟩
  exact ⟨trivial, trivial, .denied, some .continueWork, trivial, rfl, rfl, by decide⟩

theorem actual_extended_witness_refines_existing_uncaught_exception :
    UncaughtException exceptionDispatch missingCall :=
  thrownMissingHandler_implies_uncaughtException actual_throw_and_missing_same_catch_is_extended_witness

theorem no_action_catch_does_not_mean_unimplemented :
    catches.available noActionCatches .denied = some (some none) ∧
    catches.implemented noActionCatches none = some true := ⟨rfl, rfl⟩

/-- Global completeness is needed for universal exclusion, not for a known
missing required handler at one independently confirmed event. -/
abbrev incompletelyEnumerated : HandlerProvision Unit Unit Unit where
  boundary := ⟨fun _ => True, fun _ => False, fun _ _ => True, fun _ _ => True⟩
  available := fun _ _ => some none
  implemented := fun _ _ => none

theorem known_missing_case_does_not_require_global_enumeration :
    MissingHandler incompletelyEnumerated () := ⟨(), trivial, trivial, trivial, Or.inl rfl⟩

theorem incomplete_boundary_cannot_certify_all_handlers_provided :
    ¬ ProvidedAllRequired incompletelyEnumerated () := by
  intro provided
  exact provided.2.1

theorem unknown_binding_is_not_positive_full_domain_provision :
    ¬ ProvidedAllRequired policy ambiguousBinding := by
  intro provided
  obtain ⟨handler, selected, _⟩ := provided.2.2.2 key (by decide) (by decide)
  cases selected

theorem unknown_definition_is_not_positive_full_domain_provision :
    ¬ ProvidedAllRequired policy ambiguousDefinition := by
  intro provided
  obtain ⟨handler, selected, implemented⟩ := provided.2.2.2 key (by decide) (by decide)
  have same : Handler.invoke 0 = handler := Option.some.inj (Option.some.inj selected)
  subst handler
  cases implemented

end CWE.MissingHandlerExamples
