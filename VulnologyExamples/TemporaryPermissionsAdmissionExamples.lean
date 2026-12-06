import Vulnology.CWE.TemporaryPermissionsAdmissionStages
import Vulnology.CWE.TemporaryPermissionsExecutionAudit

/-! Fixed-mode actual legal executions, first errors, preserved prior effects,
aliases and role separation. Every result is derived from complete checked
command states; prospective observations never stand for actual artifacts. -/
namespace CWE.TemporaryFileExecution.AdmissionExamples

open TemporaryPermissions

private def privateLegalBehavior (result : Result) : Prop :=
  (summarize result).outcome = .done ∧
      result.committedState.map (fun state =>
        (state.files.store, state.version, state.files.handles.map FileInformationRuntime.Handle.number)) =
          some (initialStore ++ [file], 1, [5, 6]) ∧
      actualReads result = [(.source, 0, [99])] ∧
      actualListings result = [(.source, 0, [20])]

theorem fixed_safe_private_parent_really_creates_opens_reads_and_lists : privateLegalBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority privateLegal) := by
  exact Eq.mpr (congrArg privateLegalBehavior
    AdmissionStages.privateLegal_evaluate)
      (by
        unfold privateLegalBehavior
        decide +kernel)

private theorem canonical_done_seal (mode : EvaluationMode) (request : Request)
    (done : (summarize (canonicalEvaluate mode request)).outcome = .done) :
    ∃ observed : CanonicalActualRun mode, observed.request = request ∧
      observed.result = canonicalEvaluate mode request ∧
      (summarize observed.result).outcome = .done := by
  refine ⟨CanonicalActualRun.ofRequest mode request, rfl, rfl, ?_⟩
  exact done

theorem safe_legal_run_has_a_real_fixed_canonical_seal_and_done_result :
    ∃ observed : SafeActualRun, observed.request = privateLegal ∧
      observed.result = canonicalEvaluate .requireIntendedTemporaryAuthority privateLegal ∧ (summarize observed.result).outcome = .done := by
  exact canonical_done_seal .requireIntendedTemporaryAuthority privateLegal
    (fixed_safe_private_parent_really_creates_opens_reads_and_lists).1


private def publicForbiddenBehavior (result : Result) : Prop :=
  (summarize result).effects =
      [.attempt .create, .planned (.exposure .existence false),
       .failed (.admission (.unintendedExposure 1 2 1 .existence))] ∧
      result.committedState.map (fun state =>
        (state.files.store, state.environment, state.version, state.files.handles)) =
          some (initialStore, environment readSearch false, 0, []) ∧
      attempts result = [.create]

theorem public_parent_refuses_forbidden_name_before_any_actual_creation_or_artifact : publicForbiddenBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority publicForbidden) := by
  exact Eq.mpr (congrArg publicForbiddenBehavior
    AdmissionStages.publicForbidden_evaluate)
      (by
        unfold publicForbiddenBehavior
        decide +kernel)

private def publicApprovedBehavior (result : Result) : Prop :=
  (summarize result).outcome = .done ∧
      actualListings result =
        [(.creationProbe .parentDiscovery, 1, [20]), (.source, 0, [20])] ∧
      actualReads result = [(.source, 0, [99])]

theorem approved_public_name_is_a_nonempty_real_legal_execution : publicApprovedBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority publicApproved) := by
  exact Eq.mpr (congrArg publicApprovedBehavior
    AdmissionStages.publicApproved_evaluate)
      (by
        unfold publicApprovedBehavior
        decide +kernel)

private def privateAncestorGrantBehavior (result : Result) : Prop :=
  (summarize result).effects =
      [.attempt .create, .planned (.fileGrant .read false),
       .failed (.admission (.unintendedFileGrant 1 2 .read))] ∧
      result.committedState.map
        (fun state => state.files.store) = some initialStore

theorem private_ancestor_does_not_excuse_the_unintended_configured_file_grant : privateAncestorGrantBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority privateAncestorGrant) := by
  exact Eq.mpr (congrArg privateAncestorGrantBehavior
    AdmissionStages.privateAncestorGrant_evaluate)
      (by
        unfold privateAncestorGrantBehavior
        decide +kernel)

private def parentReadWithoutSearchBehavior (result : Result) : Prop :=
  (summarize result).outcome =
      .error (.admission (.unintendedExposure 1 2 1 .existence))

theorem parent_listing_does_not_gain_an_unnecessary_target_search_requirement : parentReadWithoutSearchBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority parentReadWithoutSearch) := by
  exact Eq.mpr (congrArg parentReadWithoutSearchBehavior
    AdmissionStages.parentReadWithoutSearch_evaluate)
      (by
        unfold parentReadWithoutSearchBehavior
        decide +kernel)

private def grantedFileForbiddenReadBehavior (result : Result) : Prop :=
  (summarize result).effects =
      [.attempt .create, .planned (.fileGrant .read true),
       .planned (.parentBlocked .parentDiscovery (.denied 1 1 .read)),
       .planned (.exposure (.access .read) false),
       .failed (.admission (.unintendedExposure 1 2 1 (.access .read)))]

theorem intended_file_grant_does_not_approve_independent_read_exposure : grantedFileForbiddenReadBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority grantedFileForbiddenRead) := by
  exact Eq.mpr (congrArg grantedFileForbiddenReadBehavior
    AdmissionStages.grantedFileForbiddenRead_evaluate)
      (by
        unfold grantedFileForbiddenReadBehavior
        decide +kernel)

private def unknownExposureBehavior (result : Result) : Prop :=
  (summarize result).effects =
      [.attempt .create, .failed (.scoped (.unknownExposureIntent 1 2 .existence))]

theorem unknown_planned_exposure_is_the_original_error_and_never_false_intent : unknownExposureBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority unknownExposure) := by
  exact Eq.mpr (congrArg unknownExposureBehavior
    AdmissionStages.unknownExposure_evaluate)
      (by
        unfold unknownExposureBehavior
        decide +kernel)

private def duplicatePlannedFileIntentBehavior (result : Result) : Prop :=
  (summarize result).effects =
      [.attempt .create, .failed (.scoped (.ambiguousFileIntent 1 2 .read))]

theorem duplicate_planned_intent_is_original_ambiguity_and_never_selected : duplicatePlannedFileIntentBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority duplicatePlannedFileIntent) := by
  exact Eq.mpr (congrArg duplicatePlannedFileIntentBehavior
    AdmissionStages.duplicatePlannedFileIntent_evaluate)
      (by
        unfold duplicatePlannedFileIntentBehavior
        decide +kernel)

private def laterUnknownExposureBehavior (result : Result) : Prop :=
  (summarize result).effects =
      [.attempt .create, .planned (.exposure .existence true),
       .failed (.scoped (.unknownExposureIntent 0 2 .existence))]

theorem earlier_known_plan_survives_a_later_first_unknown_intent : laterUnknownExposureBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority laterUnknownExposure) := by
  exact Eq.mpr (congrArg laterUnknownExposureBehavior
    AdmissionStages.laterUnknownExposure_evaluate)
      (by
        unfold laterUnknownExposureBehavior
        decide +kernel)

private def aliasedBehavior (result : Result) : Prop :=
  (summarize result).outcome = .done ∧
      result.committedState.map (fun state => (state.files.store, state.files.handles)) =
        some (initialStore ++ [file], [⟨5, [10, 20], 2⟩, ⟨7, [10, 20], 2⟩]) ∧
      actualReads result = [(.source, 0, [99]), (.source, 0, [99])]

theorem safe_alias_creation_and_real_reopen_keep_canonical_original_handles : aliasedBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority aliased) := by
  exact Eq.mpr (congrArg aliasedBehavior
    AdmissionStages.aliased_evaluate)
      (by
        unfold aliasedBehavior
        decide +kernel)

private def partialRequestBehavior (result : Result) : Prop :=
  (summarize result).outcome =
      .error (.admission (.unintendedExposure 1 3 4 .existence)) ∧
      result.committedState.map (fun state =>
        (state.files.store, state.version, state.files.handles.map FileInformationRuntime.Handle.number)) =
          some (initialStore ++ [secondDirectory, file], 1, [5]) ∧
      actualReads result = [(.source, 0, [99])] ∧
      attempts result = [.create, .open, .read, .create]

theorem later_admission_failure_retains_prior_real_file_handle_and_read_and_stops_suffix : partialRequestBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority partialRequest) := by
  exact Eq.mpr (congrArg partialRequestBehavior
    AdmissionStages.partialRequest_evaluate)
      (by
        unfold partialRequestBehavior
        decide +kernel)

private def sourceIsObserverBehavior (result : Result) : Prop :=
  (summarize result).outcome =
      .error (.scoped (.denied 1 1 .searchOrExecute)) ∧
      result.committedState.map
        (fun state => state.files.store) = some (initialStore ++ [file])

theorem source_actor_is_not_defaulted_to_creator_after_successful_creation : sourceIsObserverBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority sourceIsObserver) := by
  exact Eq.mpr (congrArg sourceIsObserverBehavior
    AdmissionStages.sourceIsObserver_evaluate)
      (by
        unfold sourceIsObserverBehavior
        decide +kernel)

private def reusedHandleBehavior (result : Result) : Prop :=
  (summarize result).outcome =
      .error (.scoped (.file .ambiguousHandle)) ∧
      attempts result = [.create, .open, .open]

theorem real_open_error_after_admission_keeps_original_handle_and_first_reason : reusedHandleBehavior (canonicalEvaluate .requireIntendedTemporaryAuthority reusedHandle) := by
  exact Eq.mpr (congrArg reusedHandleBehavior
    AdmissionStages.reusedHandle_evaluate)
      (by
        unfold reusedHandleBehavior
        decide +kernel)

theorem safe_execution_keeps_the_exact_complete_original_prior_audit (history : List Audit) :
    (execute (canonicalEvaluate .requireIntendedTemporaryAuthority) partialRequest history).2 =
      history ++ [⟨partialRequest.occurrence, summarize (canonicalEvaluate .requireIntendedTemporaryAuthority partialRequest)⟩] := by
  exact every_execution_retains_exact_arbitrary_prior_audit
    (canonicalEvaluate .requireIntendedTemporaryAuthority) partialRequest history


end CWE.TemporaryFileExecution.AdmissionExamples
