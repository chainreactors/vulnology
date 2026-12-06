import Vulnology.CWE.TemporaryPermissionsFrameProperties
import Vulnology.Theories.ExceptStatePrefixProperties

/-! Complete local results of the original acquisition observation. The source
loop inspects read and then write, skips denied grants, and retains an earlier
configuration when a later check fails. Reference numbers remain exact supplied
inputs; these local rules do not establish creation or open provenance. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Every premise is an original lookup result. A known false intent is retained
without approving it or replacing the original permission observation. -/
def AcquisitionEmission (environment : Environment) (observer : Nat)
    (file : Resource) (creation acquisition : Nat) (action : ModeAction)
    (frame : Frame) : Prop :=
  ∃ permission intended,
    TemporaryPermissionsRuntime.configuredPermission environment observer file action =
      .ok permission ∧
    permission.granted = true ∧
    TemporaryPermissionsRuntime.intendedFileAction environment observer file action =
      .ok intended ∧
    frame.effect = .configured ⟨file, creation, acquisition, permission, intended⟩

/-- The four complete original results of one real check. A denied permission
has no intent premise because the source does not perform that lookup. -/
inductive AcquisitionActionReturn (environment : Environment) (observer : Nat)
    (file : Resource) (creation acquisition : Nat) (action : ModeAction)
    (before : State) : Except Failure PUnit × State → Prop where
  | permissionFailed (reason : TemporaryPermissionsRuntime.Failure)
      (failed : TemporaryPermissionsRuntime.configuredPermission environment observer file action =
        .error reason) :
      AcquisitionActionReturn environment observer file creation acquisition action before
        (.error (.scoped reason), before)
  | skipped (permission : TemporaryPermissionsRuntime.PermissionObservation)
      (found : TemporaryPermissionsRuntime.configuredPermission environment observer file action =
        .ok permission) (denied : permission.granted = false) :
      AcquisitionActionReturn environment observer file creation acquisition action before
        (.ok (), before)
  | intentFailed (permission : TemporaryPermissionsRuntime.PermissionObservation)
      (found : TemporaryPermissionsRuntime.configuredPermission environment observer file action =
        .ok permission) (granted : permission.granted = true)
      (reason : TemporaryPermissionsRuntime.Failure)
      (failed : TemporaryPermissionsRuntime.intendedFileAction environment observer file action =
        .error reason) :
      AcquisitionActionReturn environment observer file creation acquisition action before
        (.error (.scoped reason), before)
  | configured (frame : Frame) (number : frame.number = before.frames.length)
      (command : frame.command = before.commandIndex) (snapshot : frame.snapshot = before.snapshot)
      (checked : AcquisitionEmission environment observer file creation acquisition action frame) :
      AcquisitionActionReturn environment observer file creation acquisition action before
        (.ok (), {before with frames := before.frames ++ [frame]})

theorem acquisition_action_returns_the_original_failure_skip_or_one_checked_configuration
    (environment : Environment) (observer : Nat) (file : Resource)
    (creation acquisition : Nat) (action : ModeAction) (before : State) :
    AcquisitionActionReturn environment observer file creation acquisition action before
      (StateT.run (ExceptT.run
        (observeAcquisitionAction environment observer file creation acquisition action)) before) := by
  cases permissionFound : TemporaryPermissionsRuntime.configuredPermission
      environment observer file action with
  | error reason =>
      have original : StateT.run (ExceptT.run
          (observeAcquisitionAction environment observer file creation acquisition action)) before =
          (.error (.scoped reason), before) := by
        simp only [observeAcquisitionAction, permissionFound, checkedScope, Except.mapError,
          ExceptState.run_bind, ExceptState.run_lift]
      rw [original]
      exact .permissionFailed reason permissionFound
  | ok permission =>
      cases granted : permission.granted with
      | false =>
          have original : StateT.run (ExceptT.run
              (observeAcquisitionAction environment observer file creation acquisition action)) before =
              (.ok (), before) := by
            simp only [observeAcquisitionAction, permissionFound, granted, checkedScope, Except.mapError,
              Bool.false_eq_true, ↓reduceIte, ExceptState.run_bind, ExceptState.run_lift,
              ExceptState.run_pure]
          rw [original]
          exact .skipped permission permissionFound granted
      | true =>
          cases intended : TemporaryPermissionsRuntime.intendedFileAction
              environment observer file action with
          | error reason =>
              have original : StateT.run (ExceptT.run
                  (observeAcquisitionAction environment observer file creation acquisition action)) before =
                  (.error (.scoped reason), before) := by
                simp only [observeAcquisitionAction, permissionFound, granted, intended,
                  checkedScope, Except.mapError, ↓reduceIte,
                  ExceptState.run_bind, ExceptState.run_lift]
              rw [original]
              exact .intentFailed permission permissionFound granted reason intended
          | ok intent =>
              let frame : Frame := ⟨before.frames.length, before.commandIndex, before.snapshot,
                .configured ⟨file, creation, acquisition, permission, intent⟩⟩
              have original : StateT.run (ExceptT.run
                  (observeAcquisitionAction environment observer file creation acquisition action)) before =
                  (.ok (), {before with frames := before.frames ++ [frame]}) := by
                simp only [observeAcquisitionAction, permissionFound, granted, intended,
                  checkedScope, frame, Except.mapError, Except.map, ↓reduceIte,
                  ExceptState.run_bind, ExceptState.run_lift, ExceptState.run_pure,
                  recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot]
              rw [original]
              exact .configured frame rfl rfl rfl
                ⟨permission, intent, permissionFound, granted, intended, rfl⟩

/-- A failed check has no partial configuration. This is local state retention,
not rollback of configurations emitted by earlier checks in the source loop. -/
theorem failed_acquisition_action_retains_its_entire_initial_state
    (environment : Environment) (observer : Nat) (file : Resource)
    (creation acquisition : Nat) (action : ModeAction) (before after : State) (reason : Failure)
    (failed : StateT.run (ExceptT.run
      (observeAcquisitionAction environment observer file creation acquisition action)) before =
        (.error reason, after)) : after = before := by
  have original := acquisition_action_returns_the_original_failure_skip_or_one_checked_configuration
    environment observer file creation acquisition action before
  rw [failed] at original
  cases original <;> rfl

/-- The source captures its environment and observer once. The shared bridge
relates its real for loop to List.forM with the same original helper and order. -/
theorem acquisition_observation_runs_the_original_ordered_actions
    (file : Resource) (creation acquisition : Nat) (before : State) (observer : Nat)
    (known : CheckedInput.require Failure.unknownObserver before.observer = .ok observer) :
    StateT.run (ExceptT.run (observeAcquisition file creation acquisition)) before =
      StateT.run (ExceptT.run ([ModeAction.read, ModeAction.write].forM
        (observeAcquisitionAction before.environment observer file creation acquisition))) before := by
  have original : StateT.run (ExceptT.run (observeAcquisition file creation acquisition)) before =
      StateT.run (ExceptT.run
        ((forIn [ModeAction.read, ModeAction.write] PUnit.unit
          (fun action _ => observeAcquisitionAction before.environment observer file creation acquisition action >>=
            fun _ => pure (ForInStep.yield PUnit.unit))) >>= fun _ => pure PUnit.unit)) before := by
    simp only [observeAcquisition, ExceptState.run_bind, ExceptState.run_get,
      ExceptState.run_lift, known]
  rw [original, ExceptState.forIn_yield_eq_forM, ExceptState.run_bind]
  cases loopRun : StateT.run (ExceptT.run ([ModeAction.read, ModeAction.write].forM
      (observeAcquisitionAction before.environment observer file creation acquisition))) before with
  | mk outcome after =>
      cases outcome with
      | error reason => rfl
      | ok value =>
          cases value
          exact ExceptState.run_pure PUnit.unit after

private theorem acquisition_observer_failure
    (file : Resource) (creation acquisition : Nat) (before : State) (reason : Failure)
    (unknown : CheckedInput.require Failure.unknownObserver before.observer = .error reason) :
    StateT.run (ExceptT.run (observeAcquisition file creation acquisition)) before =
      (.error reason, before) := by
  simp only [observeAcquisition, ExceptState.run_bind, ExceptState.run_get,
    ExceptState.run_lift, unknown]

/-- The returned error and state are complete. Each branch describes original
check results; this proposition does not introduce another action or evaluator. -/
inductive AcquisitionObservationReturn (file : Resource) (creation acquisition : Nat)
    (before : State) : Except Failure Unit × State → Prop where
  | observerFailed (reason : Failure)
      (unknown : CheckedInput.require Failure.unknownObserver before.observer = .error reason) :
      AcquisitionObservationReturn file creation acquisition before (.error reason, before)
  | readFailed (observer : Nat)
      (known : CheckedInput.require Failure.unknownObserver before.observer = .ok observer)
      (reason : Failure) (after : State)
      (read : AcquisitionActionReturn before.environment observer file creation acquisition .read
        before (.error reason, after)) :
      AcquisitionObservationReturn file creation acquisition before (.error reason, after)
  | writeReturned (observer : Nat)
      (known : CheckedInput.require Failure.unknownObserver before.observer = .ok observer)
      (middle after : State) (outcome : Except Failure PUnit)
      (read : AcquisitionActionReturn before.environment observer file creation acquisition .read
        before (.ok (), middle))
      (write : AcquisitionActionReturn before.environment observer file creation acquisition .write
        middle (outcome, after)) :
      AcquisitionObservationReturn file creation acquisition before (outcome, after)

theorem acquisition_observation_returns_the_original_ordered_check_outcomes
    (file : Resource) (creation acquisition : Nat) (before : State) :
    AcquisitionObservationReturn file creation acquisition before
      (StateT.run (ExceptT.run (observeAcquisition file creation acquisition)) before) := by
  cases observerFound : CheckedInput.require Failure.unknownObserver before.observer with
  | error reason =>
      rw [acquisition_observer_failure file creation acquisition before reason observerFound]
      exact .observerFailed reason observerFound
  | ok observer =>
      rw [acquisition_observation_runs_the_original_ordered_actions file creation acquisition before
        observer observerFound]
      change AcquisitionObservationReturn file creation acquisition before
        (StateT.run (ExceptT.run
          (observeAcquisitionAction before.environment observer file creation acquisition .read >>=
            fun _ => observeAcquisitionAction before.environment observer file creation acquisition .write >>=
              fun _ => pure ())) before)
      rw [ExceptState.run_bind]
      cases readRun : StateT.run (ExceptT.run
          (observeAcquisitionAction before.environment observer file creation acquisition .read)) before with
      | mk readResult middle =>
          have readReturn := acquisition_action_returns_the_original_failure_skip_or_one_checked_configuration
            before.environment observer file creation acquisition .read before
          rw [readRun] at readReturn
          cases readResult with
          | error reason => exact .readFailed observer observerFound reason middle readReturn
          | ok value =>
              cases value
              dsimp only
              rw [ExceptState.run_bind]
              cases writeRun : StateT.run (ExceptT.run
                  (observeAcquisitionAction before.environment observer file creation acquisition .write)) middle with
              | mk writeResult after =>
                  have writeReturn := acquisition_action_returns_the_original_failure_skip_or_one_checked_configuration
                    before.environment observer file creation acquisition .write middle
                  rw [writeRun] at writeReturn
                  cases writeResult with
                  | error reason =>
                      exact .writeReturned observer observerFound middle after (.error reason)
                        readReturn writeReturn
                  | ok value =>
                      cases value
                      exact .writeReturned observer observerFound middle after (.ok ())
                        readReturn writeReturn

/-- Snapshot equality covers the entire filesystem and original environment.
Only the transcript grows, with original numbering and checked configured data. -/
abbrev AcquisitionExtension (file : Resource) (creation acquisition : Nat)
    (before after : State) : Prop :=
  SnapshotFrameExtension (fun frame =>
    ∃ observer action,
      CheckedInput.require Failure.unknownObserver before.observer = .ok observer ∧
      action ∈ [ModeAction.read, ModeAction.write] ∧
      AcquisitionEmission before.environment observer file creation acquisition action frame) before after

private theorem acquisition_return_extends_history
    (file : Resource) (creation acquisition : Nat) (origin before : State) (observer : Nat)
    (known : CheckedInput.require Failure.unknownObserver origin.observer = .ok observer)
    (action : ModeAction) (relevant : action ∈ [ModeAction.read, ModeAction.write])
    (history : AcquisitionExtension file creation acquisition origin before)
    (returned : Except Failure PUnit × State)
    (checked : AcquisitionActionReturn origin.environment observer file creation acquisition action before returned) :
    AcquisitionExtension file creation acquisition origin returned.2 := by
  cases checked with
  | permissionFailed reason failed => exact history
  | skipped permission found denied => exact history
  | intentFailed permission found granted reason failed => exact history
  | configured frame number command snapshot checked =>
      exact SnapshotFrameExtension.append_one history frame number command snapshot
        ⟨observer, action, known, relevant, checked⟩

private theorem acquisition_action_preserves_history
    (file : Resource) (creation acquisition : Nat) (origin : State) (observer : Nat)
    (known : CheckedInput.require Failure.unknownObserver origin.observer = .ok observer)
    (action : ModeAction) (relevant : action ∈ [ModeAction.read, ModeAction.write]) :
    ExceptState.Preserves (AcquisitionExtension file creation acquisition origin)
      (observeAcquisitionAction origin.environment observer file creation acquisition action) := by
  intro before history
  exact acquisition_return_extends_history file creation acquisition origin before observer known
    action relevant history _
    (acquisition_action_returns_the_original_failure_skip_or_one_checked_configuration
      origin.environment observer file creation acquisition action before)

/-- This holds for every original result, including an error after a read
configuration. Both checks use the once-captured environment and observer. -/
theorem acquisition_retains_the_original_snapshot_and_only_appends_checked_configurations
    (file : Resource) (creation acquisition : Nat) (before : State) :
    AcquisitionExtension file creation acquisition before
      (StateT.run (ExceptT.run (observeAcquisition file creation acquisition)) before).2 := by
  cases observerFound : CheckedInput.require Failure.unknownObserver before.observer with
  | error reason =>
      rw [acquisition_observer_failure file creation acquisition before reason observerFound]
      exact SnapshotFrameExtension.refl _ before
  | ok observer =>
      rw [acquisition_observation_runs_the_original_ordered_actions file creation acquisition before
        observer observerFound]
      change AcquisitionExtension file creation acquisition before
        (StateT.run (ExceptT.run
          (observeAcquisitionAction before.environment observer file creation acquisition .read >>=
            fun _ => observeAcquisitionAction before.environment observer file creation acquisition .write >>=
              fun _ => pure ())) before).2
      have readPreserved := acquisition_action_preserves_history file creation acquisition before observer
        observerFound .read (by simp)
      have writePreserved := acquisition_action_preserves_history file creation acquisition before observer
        observerFound .write (by simp)
      exact (ExceptState.preserves_bind _ _ _ readPreserved (fun _ =>
        ExceptState.preserves_bind _ _ _ writePreserved (fun _ =>
          ExceptState.preserves_pure _ PUnit.unit))) before
        (SnapshotFrameExtension.refl _ before)

/-- A missing observer fails before the loop. Otherwise the split identifies
one original read/write occurrence: its successful prefix remains committed,
the failing check keeps the same typed error and its entire entry state, and
no check from the suffix is needed. -/
theorem acquisition_failure_retains_the_exact_original_action_prefix
    (file : Resource) (creation acquisition : Nat) (before after : State) (reason : Failure)
    (failed : StateT.run (ExceptT.run (observeAcquisition file creation acquisition)) before =
      (.error reason, after)) :
    (CheckedInput.require Failure.unknownObserver before.observer = .error reason ∧ after = before) ∨
      ∃ (observer : Nat) (checked : List ModeAction) (action : ModeAction)
        (suffix : List ModeAction) (middle : State),
        CheckedInput.require Failure.unknownObserver before.observer = .ok observer ∧
        [ModeAction.read, ModeAction.write] = checked ++ action :: suffix ∧
        StateT.run (ExceptT.run (checked.forM
          (observeAcquisitionAction before.environment observer file creation acquisition))) before =
            (.ok (), middle) ∧
        StateT.run (ExceptT.run
          (observeAcquisitionAction before.environment observer file creation acquisition action)) middle =
            (.error reason, after) ∧
        after = middle := by
  cases observerFound : CheckedInput.require Failure.unknownObserver before.observer with
  | error originalReason =>
      rw [acquisition_observer_failure file creation acquisition before originalReason observerFound] at failed
      cases failed
      exact Or.inl ⟨rfl, rfl⟩
  | ok observer =>
      rw [acquisition_observation_runs_the_original_ordered_actions file creation acquisition before
        observer observerFound] at failed
      obtain ⟨checked, action, suffix, middle, split, prefixRun, failedAction⟩ :=
        (ExceptState.forM_failure_iff_prefix
          (observeAcquisitionAction before.environment observer file creation acquisition)
          [ModeAction.read, ModeAction.write] before after reason).mp failed
      exact Or.inr ⟨observer, checked, action, suffix, middle, rfl, split, prefixRun, failedAction,
        failed_acquisition_action_retains_its_entire_initial_state before.environment observer file
          creation acquisition action middle after reason failedAction⟩

end CWE.TemporaryFileExecution
