import Vulnology.Mod.TemporaryPermissionsAdmission
import Vulnology.Theories.ExceptStatePrefixProperties

/-! Coverage of the original successful admission, not merely approval of
already emitted plans. Every intent is the original independent query and
every intermediate action comes from an actual source bind/forM prefix. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- The observer is the original configured-rights subject. Exposure subjects
are the original deduplicated observer/source pair; neither is defaulted to
the creator. A source classification is required only in a reachable search
branch. Blocked or unqueried intentions are not assigned a Boolean value. -/
structure AdmissionCoverage (input : Creation) (prepared : CreationContext)
    (before : State) (observer : Nat) (observerClass : PrincipalClass) : Prop where
  knownObserver : CheckedInput.require Failure.unknownObserver before.observer = .ok observer
  classifiedObserver : prospectiveClass before.environment observer prepared input.id = .ok observerClass
  fileGrant : ∀ action ∈ [ModeAction.read, ModeAction.write],
    (prepared.mode.effective.forClass observerClass).permits action = true →
      futureFileIntent before.environment observer input.id action = .ok true
  existence : ∀ actor ∈ [observer, before.actor].eraseDups, ∀ ancestors,
    TemporaryPermissionsRuntime.searchAncestors before.environment actor prepared.directory = .ok ancestors →
    (TemporaryPermissionsRuntime.configuredPermission before.environment actor prepared.directory .read >>=
      TemporaryPermissionsRuntime.requireGrant) = .ok () →
    futureExposureIntent before.environment actor input.id .existence = .ok true
  readAccess : ∀ actor ∈ [observer, before.actor].eraseDups, ∀ ancestors,
    TemporaryPermissionsRuntime.searchAncestors before.environment actor prepared.directory = .ok ancestors →
    (TemporaryPermissionsRuntime.configuredPermission before.environment actor prepared.directory .searchOrExecute >>=
      TemporaryPermissionsRuntime.requireGrant) = .ok () →
    ∃ principalClass,
      prospectiveClass before.environment actor prepared input.id = .ok principalClass ∧
      ((prepared.mode.effective.forClass principalClass).permits .read = true →
        futureExposureIntent before.environment actor input.id (.access .read) = .ok true)

/-- Consume only the actual original bind. No replacement action or residual
continuation is defined; the continuation is inferred from its source call. -/
private theorem coverage_successful_bind {Value : Type} (operation : Action Value)
    (continuation : Value → Action Unit) (before after : State)
    (actual : StateT.run (ExceptT.run (operation >>= continuation)) before = (.ok (), after)) :
    ∃ value middle,
      StateT.run (ExceptT.run operation) before = (.ok value, middle) ∧
      StateT.run (ExceptT.run (continuation value)) middle = (.ok (), after) := by
  rw [ExceptState.run_bind] at actual
  cases original : StateT.run (ExceptT.run operation) before with
  | mk result middle =>
      rw [original] at actual
      cases result with
      | error reason => cases actual
      | ok value => exact ⟨value, middle, rfl, actual⟩

/-- Select one real successful occurrence from the original ordered forM.
The prefix preserves its entire original snapshot by the existing PlanOnly
law. Repeated values require no uniqueness or replacement loop. -/
private theorem coverage_successful_loop_member {Item : Type} (entries : List Item)
    (operation : Item → Action PUnit) (each : ∀ item, PlanOnly (operation item))
    (before after : State) (item : Item) :
    StateT.run (ExceptT.run (entries.forM operation)) before = (.ok (), after) →
    item ∈ entries →
    ∃ start finish, ProspectiveExtension before start ∧
      StateT.run (ExceptT.run (operation item)) start = (.ok (), finish) := by
  induction entries generalizing before with
  | nil =>
      intro actual member
      cases member
  | cons head tail retained =>
      intro actual member
      obtain ⟨middle, firstRun, rest⟩ :=
        (ExceptState.forM_cons_success_iff operation head tail before after).mp actual
      rcases List.mem_cons.mp member with same | present
      · subst item
        exact ⟨before, middle, prospective_refl before, firstRun⟩
      · obtain ⟨start, finish, retainedPrefix, selected⟩ := retained middle rest present
        have first := each head before
        rw [firstRun] at first
        exact ⟨start, finish, prospective_trans first retainedPrefix, selected⟩

private theorem coverage_successful_file_grant (input : Creation) (prepared : CreationContext)
    (observer : Nat) (principalClass : PrincipalClass) (action : ModeAction) (before after : State)
    (actual : StateT.run (ExceptT.run
      (plannedFileGrant input prepared observer principalClass action)) before = (.ok (), after))
    (permitted : (prepared.mode.effective.forClass principalClass).permits action = true) :
    futureFileIntent before.environment observer input.id action = .ok true := by
  unfold plannedFileGrant at actual
  simp only [permitted, ↓reduceIte] at actual
  rw [ExceptState.run_bind, ExceptState.run_get] at actual
  dsimp only at actual
  rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift] at actual
  cases intended : futureFileIntent before.environment observer input.id action with
  | error reason =>
      rw [intended, Except.mapError] at actual
      dsimp only at actual
      cases actual
  | ok allowed =>
      rw [intended, Except.mapError] at actual
      dsimp only at actual
      cases allowed with
      | true => rfl
      | false =>
          rw [ExceptState.run_bind,
            recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot] at actual
          simp only [Bool.not, ↓reduceIte] at actual
          rw [ExceptState.run_throw] at actual
          cases actual

private theorem coverage_successful_exposure (input : Creation) (prepared : CreationContext)
    (actor : Nat) (exposure : TemporaryFileExposure ModeAction) (before after : State)
    (actual : StateT.run (ExceptT.run (plannedExposure input prepared actor exposure)) before =
      (.ok (), after)) :
    futureExposureIntent before.environment actor input.id exposure = .ok true := by
  unfold plannedExposure at actual
  rw [ExceptState.run_bind, ExceptState.run_get] at actual
  dsimp only at actual
  rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift] at actual
  cases intended : futureExposureIntent before.environment actor input.id exposure with
  | error reason =>
      rw [intended, Except.mapError] at actual
      dsimp only at actual
      cases actual
  | ok allowed =>
      rw [intended, Except.mapError] at actual
      dsimp only at actual
      cases allowed with
      | true => rfl
      | false =>
          rw [ExceptState.run_bind,
            recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot] at actual
          simp only [Bool.not, ↓reduceIte] at actual
          rw [ExceptState.run_throw] at actual
          cases actual

/-- A granted original required-permission result selects the actual true
return. Unknown/ambiguous/unsupported errors and false grants are never
converted into true; the real parentBit call remains the only action. -/
private theorem coverage_granted_parent_bit (actor : Nat) (directory : Resource)
    (probe : Probe) (action : ModeAction) (before after : State) (result : Bool)
    (actual : StateT.run (ExceptT.run (parentBit actor directory probe action)) before =
      (.ok result, after))
    (granted : (TemporaryPermissionsRuntime.configuredPermission before.environment actor directory action >>=
      TemporaryPermissionsRuntime.requireGrant) = .ok ()) : result = true := by
  cases permissionFound : TemporaryPermissionsRuntime.configuredPermission
      before.environment actor directory action with
  | error reason =>
      simp only [permissionFound, bind, Except.bind] at granted
      cases granted
  | ok permission =>
      have required : TemporaryPermissionsRuntime.requireGrant permission = .ok () := by
        simpa only [permissionFound, bind, Except.bind] using granted
      unfold parentBit at actual
      rw [ExceptState.run_bind, ExceptState.run_get] at actual
      dsimp only at actual
      rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift,
        permissionFound, Except.mapError] at actual
      dsimp only at actual
      rw [required] at actual
      dsimp only at actual
      rw [ExceptState.run_pure] at actual
      cases actual
      rfl

private theorem coverage_subject_existence (input : Creation) (prepared : CreationContext)
    (actor : Nat) (before after : State)
    (actual : StateT.run (ExceptT.run (planSubject input prepared actor)) before = (.ok (), after))
    (ancestors : List TemporaryPermissionsRuntime.AncestorObservation)
    (searched : TemporaryPermissionsRuntime.searchAncestors before.environment actor prepared.directory = .ok ancestors)
    (granted : (TemporaryPermissionsRuntime.configuredPermission before.environment actor prepared.directory .read >>=
      TemporaryPermissionsRuntime.requireGrant) = .ok ()) :
    futureExposureIntent before.environment actor input.id .existence = .ok true := by
  unfold planSubject at actual
  rw [ExceptState.run_bind, ExceptState.run_get] at actual
  dsimp only at actual
  rw [searched] at actual
  dsimp only at actual
  obtain ⟨names, namesAfter, namesRun, rest⟩ := coverage_successful_bind _ _ _ _ actual
  have selected := coverage_granted_parent_bit actor prepared.directory .parentDiscovery .read
    before namesAfter names namesRun granted
  subst names
  simp only [↓reduceIte] at rest
  obtain ⟨boundUnit, exposureAfter, exposureRun, _⟩ := coverage_successful_bind _ _ _ _ rest
  cases boundUnit
  have retainedPrefix := plan_parent_bit actor prepared.directory .parentDiscovery .read before
  rw [namesRun] at retainedPrefix
  have sameEnvironment : namesAfter.environment = before.environment :=
    congrArg Snapshot.environment retainedPrefix.1
  have intended := coverage_successful_exposure input prepared actor .existence
    namesAfter exposureAfter exposureRun
  simpa only [sameEnvironment] using intended

/-- Parent read is consumed in its original position, including its possible
blocked false result. Only parent search gates the later classification/read
branch. This does not add an unnecessary parent-read grant premise. -/
private theorem coverage_subject_read (input : Creation) (prepared : CreationContext)
    (actor : Nat) (before after : State)
    (actual : StateT.run (ExceptT.run (planSubject input prepared actor)) before = (.ok (), after))
    (ancestors : List TemporaryPermissionsRuntime.AncestorObservation)
    (searched : TemporaryPermissionsRuntime.searchAncestors before.environment actor prepared.directory = .ok ancestors)
    (granted : (TemporaryPermissionsRuntime.configuredPermission before.environment actor prepared.directory .searchOrExecute >>=
      TemporaryPermissionsRuntime.requireGrant) = .ok ()) :
    ∃ principalClass,
      prospectiveClass before.environment actor prepared input.id = .ok principalClass ∧
      ((prepared.mode.effective.forClass principalClass).permits .read = true →
        futureExposureIntent before.environment actor input.id (.access .read) = .ok true) := by
  unfold planSubject at actual
  rw [ExceptState.run_bind, ExceptState.run_get] at actual
  dsimp only at actual
  rw [searched] at actual
  dsimp only at actual
  obtain ⟨names, namesAfter, namesRun, rest⟩ := coverage_successful_bind _ _ _ _ actual
  obtain ⟨boundUnit, existenceAfter, existenceRun, rest⟩ := coverage_successful_bind _ _ _ _ rest
  cases boundUnit
  have namesPrefix := plan_parent_bit actor prepared.directory .parentDiscovery .read before
  rw [namesRun] at namesPrefix
  have existencePrefix := plan_if names (plannedExposure input prepared actor .existence)
    (plan_exposure input prepared actor .existence) namesAfter
  rw [existenceRun] at existencePrefix
  have retainedPrefix := prospective_trans namesPrefix existencePrefix
  have sameEnvironment : existenceAfter.environment = before.environment :=
    congrArg Snapshot.environment retainedPrefix.1
  obtain ⟨search, searchAfter, searchRun, rest⟩ := coverage_successful_bind _ _ _ _ rest
  have currentGrant : (TemporaryPermissionsRuntime.configuredPermission existenceAfter.environment
      actor prepared.directory .searchOrExecute >>= TemporaryPermissionsRuntime.requireGrant) = .ok () := by
    rw [sameEnvironment]
    exact granted
  have selected := coverage_granted_parent_bit actor prepared.directory .fileRead .searchOrExecute
    existenceAfter searchAfter search searchRun currentGrant
  subst search
  simp only [↓reduceIte] at rest
  rw [ExceptState.run_bind, ExceptState.run_lift] at rest
  cases classified : prospectiveClass before.environment actor prepared input.id with
  | error reason =>
      rw [classified] at rest
      dsimp only at rest
      cases rest
  | ok principalClass =>
      rw [classified] at rest
      dsimp only at rest
      refine ⟨principalClass, rfl, ?_⟩
      intro permitted
      simp only [permitted, ↓reduceIte] at rest
      have searchPrefix := plan_parent_bit actor prepared.directory .fileRead .searchOrExecute existenceAfter
      rw [searchRun] at searchPrefix
      have completePrefix := prospective_trans retainedPrefix searchPrefix
      have currentEnvironment : searchAfter.environment = before.environment :=
        congrArg Snapshot.environment completePrefix.1
      have intended := coverage_successful_exposure input prepared actor (.access .read)
        searchAfter after rest
      simpa only [currentEnvironment] using intended

/-- Original successful admission covers every positive configured grant and
both subjects' reachable name/read exposures with independent true intentions.
The original plan-only extension is retained, without relabeling old frames. -/
theorem successful_admission_covers_original_authority (input : Creation)
    (prepared : CreationContext) (before after : State)
    (actual : StateT.run (ExceptT.run (admitCreation input prepared)) before = (.ok (), after)) :
    ProspectiveExtension before after ∧
      ∃ observer observerClass, AdmissionCoverage input prepared before observer observerClass := by
  have extension := admission_preserves_all_original_execution_data_and_appends_only_prospective_records
    input prepared before
  rw [actual] at extension
  refine ⟨extension, ?_⟩
  unfold admitCreation at actual
  rw [ExceptState.run_bind, ExceptState.run_get] at actual
  dsimp only at actual
  rw [ExceptState.run_bind, ExceptState.run_lift] at actual
  cases observerFound : CheckedInput.require Failure.unknownObserver before.observer with
  | error reason =>
      rw [observerFound] at actual
      dsimp only at actual
      cases actual
  | ok observer =>
      rw [observerFound] at actual
      dsimp only at actual
      rw [ExceptState.run_bind, ExceptState.run_lift] at actual
      cases classified : prospectiveClass before.environment observer prepared input.id with
      | error reason =>
          rw [classified] at actual
          dsimp only at actual
          cases actual
      | ok observerClass =>
          rw [classified] at actual
          dsimp only at actual
          obtain ⟨boundUnit, grantsAfter, grantsRun, subjectsRun⟩ := coverage_successful_bind _ _ _ _ actual
          cases boundUnit
          have grantsPrefix := plan_forM [ModeAction.read, ModeAction.write]
            (fun action => plannedFileGrant input prepared observer observerClass action)
            (fun action => plan_file_grant input prepared observer observerClass action) before
          rw [grantsRun] at grantsPrefix
          have eachSubject : ∀ actor ∈ [observer, before.actor].eraseDups,
              ∃ start finish, ProspectiveExtension before start ∧
                StateT.run (ExceptT.run (planSubject input prepared actor)) start = (.ok (), finish) := by
            intro actor present
            obtain ⟨start, finish, retainedPrefix, selected⟩ := coverage_successful_loop_member
              ([observer, before.actor].eraseDups) (planSubject input prepared)
              (fun subject => plan_subject input prepared subject) grantsAfter after actor subjectsRun present
            exact ⟨start, finish, prospective_trans grantsPrefix retainedPrefix, selected⟩
          refine ⟨observer, observerClass, observerFound, classified, ?_, ?_, ?_⟩
          · intro action present permitted
            obtain ⟨start, finish, retainedPrefix, selected⟩ := coverage_successful_loop_member
              [ModeAction.read, ModeAction.write]
              (fun operation => plannedFileGrant input prepared observer observerClass operation)
              (fun operation => plan_file_grant input prepared observer observerClass operation)
              before grantsAfter action grantsRun present
            have sameEnvironment : start.environment = before.environment :=
              congrArg Snapshot.environment retainedPrefix.1
            have intended := coverage_successful_file_grant input prepared observer observerClass action
              start finish selected permitted
            simpa only [sameEnvironment] using intended
          · intro actor present ancestors searched granted
            obtain ⟨start, finish, retainedPrefix, selected⟩ := eachSubject actor present
            have sameEnvironment : start.environment = before.environment :=
              congrArg Snapshot.environment retainedPrefix.1
            have currentSearch : TemporaryPermissionsRuntime.searchAncestors start.environment actor prepared.directory =
                .ok ancestors := by rw [sameEnvironment]; exact searched
            have currentGrant : (TemporaryPermissionsRuntime.configuredPermission start.environment actor
                prepared.directory .read >>= TemporaryPermissionsRuntime.requireGrant) = .ok () := by
              rw [sameEnvironment]
              exact granted
            have intended := coverage_subject_existence input prepared actor start finish selected
              ancestors currentSearch currentGrant
            simpa only [sameEnvironment] using intended
          · intro actor present ancestors searched granted
            obtain ⟨start, finish, retainedPrefix, selected⟩ := eachSubject actor present
            have sameEnvironment : start.environment = before.environment :=
              congrArg Snapshot.environment retainedPrefix.1
            have currentSearch : TemporaryPermissionsRuntime.searchAncestors start.environment actor prepared.directory =
                .ok ancestors := by rw [sameEnvironment]; exact searched
            have currentGrant : (TemporaryPermissionsRuntime.configuredPermission start.environment actor
                prepared.directory .searchOrExecute >>= TemporaryPermissionsRuntime.requireGrant) = .ok () := by
              rw [sameEnvironment]
              exact granted
            have covered := coverage_subject_read input prepared actor start finish selected
              ancestors currentSearch currentGrant
            simpa only [sameEnvironment] using covered

end CWE.TemporaryFileExecution
