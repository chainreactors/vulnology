import Vulnology.CWE.TemporaryPermissionsFrameProperties
import Vulnology.Theories.ExceptStatePrefixProperties

/-! Local transcript laws for the original discovery action. The observation
is an arbitrary supplied value: these laws identify actual local emissions,
not canonical validity, complete discovery, or approval of their intent. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Every check is the original check, including the original Boolean node
guard. An explicit false intent is retained as a successful observation. -/
def DiscoveryEmission (environment : Environment) (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation)
    (receipt : CreatedReceipt) (frame : Frame) : Prop :=
  ∃ file intended,
    receipt.file.node.parent = some observation.directory.node.id ∧
    unique .inconsistentDiscovery .inconsistentDiscovery receipt.file.node.id
      ((FileAccessRuntime.children observation.directory).map fun child => (child.node.id, child)) =
        .ok file ∧
    (file.node != receipt.file.node || receipt.directory.node.id != observation.directory.node.id) = false ∧
    observation.artifact.values.contains file.node.name = true ∧
    TemporaryPermissionsRuntime.intendedExposure environment observation.permission.actor
      file .existence = .ok intended ∧
    frame.effect = .exposed ⟨file, observation.directory, receipt.frame, operationFrame,
      observation.permission.actor, observation.permission, .existence, intended⟩

/-- Snapshot equality covers files, environment, version, actor, creator and
observer. Only the returned transcript may grow, with original emit numbering. -/
def DiscoveryExtension (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation) (before after : State) : Prop :=
  SnapshotFrameExtension (fun frame =>
    ∃ receipt ∈ before.creations,
      DiscoveryEmission before.environment operationFrame observation receipt frame) before after

private def ReceiptReturn (environment : Environment) (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation)
    (receipt : CreatedReceipt) (before : State) (returned : Except Failure PUnit × State) : Prop :=
  returned.2 = before ∨
    ∃ frame,
      frame.number = before.frames.length ∧ frame.command = before.commandIndex ∧
      frame.snapshot = before.snapshot ∧
      DiscoveryEmission environment operationFrame observation receipt frame ∧
      returned = (.ok (), {before with frames := before.frames ++ [frame]})

private theorem original_receipt_return (environment : Environment) (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation)
    (receipt : CreatedReceipt) (before : State) :
    ReceiptReturn environment operationFrame observation receipt before
      (StateT.run (ExceptT.run
        (observeDiscoveryReceipt environment operationFrame observation receipt)) before) := by
  by_cases parent : receipt.file.node.parent = some observation.directory.node.id
  · cases selected : unique .inconsistentDiscovery .inconsistentDiscovery receipt.file.node.id
        ((FileAccessRuntime.children observation.directory).map fun child => (child.node.id, child)) with
    | error reason =>
        left
        simp only [observeDiscoveryReceipt, parent, selected, ↓reduceIte,
          ExceptState.run_bind, ExceptState.run_lift, ExceptState.run_throw, ExceptState.run_pure]
    | ok file =>
        cases matching : (file.node != receipt.file.node ||
            receipt.directory.node.id != observation.directory.node.id) with
        | true =>
            left
            simp only [observeDiscoveryReceipt, parent, selected, matching, ↓reduceIte,
              Bool.false_eq_true,
              ExceptState.run_bind, ExceptState.run_lift, ExceptState.run_throw, ExceptState.run_pure]
        | false =>
            cases listed : observation.artifact.values.contains file.node.name with
            | false =>
                left
                simp only [observeDiscoveryReceipt, parent, selected, matching, listed, ↓reduceIte,
                  Bool.not, Bool.false_eq_true,
                  ExceptState.run_bind, ExceptState.run_lift, ExceptState.run_throw, ExceptState.run_pure]
            | true =>
                cases intended : TemporaryPermissionsRuntime.intendedExposure environment
                    observation.permission.actor file .existence with
                | error reason =>
                    left
                    simp only [observeDiscoveryReceipt, parent, selected, matching, listed, ↓reduceIte,
                      intended, checkedScope, Except.mapError, Bool.not, Bool.false_eq_true,
                      ExceptState.run_bind, ExceptState.run_lift, ExceptState.run_throw, ExceptState.run_pure]
                | ok intent =>
                    let frame : Frame := ⟨before.frames.length, before.commandIndex, before.snapshot,
                      .exposed ⟨file, observation.directory, receipt.frame, operationFrame,
                        observation.permission.actor, observation.permission, .existence, intent⟩⟩
                    right
                    refine ⟨frame, rfl, rfl, rfl,
                      ⟨file, intent, parent, selected, matching, listed, intended, rfl⟩, ?_⟩
                    simp only [observeDiscoveryReceipt, parent, selected, matching, listed, ↓reduceIte,
                      intended, checkedScope, Except.mapError, Bool.not, Bool.false_eq_true, frame,
                      ExceptState.run_bind, ExceptState.run_lift, ExceptState.run_pure,
                      recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot]
  · left
    simp only [observeDiscoveryReceipt, parent, ↓reduceIte, ExceptState.run_pure]

/-- No failed receipt emits a partial exposure. The exact failure itself is
neither converted nor replaced by this state assertion. -/
theorem failed_discovery_receipt_retains_its_entire_initial_state
    (environment : Environment) (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation)
    (receipt : CreatedReceipt) (before after : State) (reason : Failure)
    (failed : StateT.run (ExceptT.run
      (observeDiscoveryReceipt environment operationFrame observation receipt)) before =
        (.error reason, after)) : after = before := by
  have original := original_receipt_return environment operationFrame observation receipt before
  rw [failed] at original
  rcases original with unchanged | ⟨frame, _, _, _, _, emitted⟩
  · exact unchanged
  · cases emitted

private theorem discovery_refl (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation) (before : State) :
    DiscoveryExtension operationFrame observation before before := by
  exact SnapshotFrameExtension.refl _ before

private theorem receipt_extends_history (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation) (origin before : State)
    (receipt : CreatedReceipt) (present : receipt ∈ origin.creations)
    (history : DiscoveryExtension operationFrame observation origin before) :
    DiscoveryExtension operationFrame observation origin
      (StateT.run (ExceptT.run
        (observeDiscoveryReceipt origin.environment operationFrame observation receipt)) before).2 := by
  have original := original_receipt_return origin.environment operationFrame observation receipt before
  rcases original with unchanged | ⟨frame, number, command, snapshot, checked, emitted⟩
  · rw [unchanged]
    exact history
  · rw [emitted]
    exact SnapshotFrameExtension.append_one history frame number command snapshot
      ⟨receipt, present, checked⟩

private theorem discovery_receipts_extend_history (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation) (origin : State)
    (receipts : List CreatedReceipt) :
    (∀ receipt ∈ receipts, receipt ∈ origin.creations) →
    ∀ before, DiscoveryExtension operationFrame observation origin before →
      DiscoveryExtension operationFrame observation origin
      (StateT.run (ExceptT.run (receipts.forM
        (observeDiscoveryReceipt origin.environment operationFrame observation))) before).2 := by
  induction receipts with
  | nil =>
      intro owned before history
      exact history
  | cons head tail ih =>
      intro owned before history
      change DiscoveryExtension operationFrame observation origin
        (StateT.run (ExceptT.run
          (observeDiscoveryReceipt origin.environment operationFrame observation head >>=
            fun _ => tail.forM (observeDiscoveryReceipt origin.environment operationFrame observation))) before).2
      rw [ExceptState.run_bind]
      cases actual : StateT.run (ExceptT.run
          (observeDiscoveryReceipt origin.environment operationFrame observation head)) before with
      | mk outcome middle =>
          have retained := receipt_extends_history operationFrame observation origin before head
            (owned head (by simp)) history
          rw [actual] at retained
          cases outcome with
          | error reason => exact retained
          | ok value =>
              exact ih (fun receipt member => owned receipt (by simp [member])) middle retained

/-- This describes every returned state, including a failure after earlier
checked emissions. It requires no well-formedness claim about the observation. -/
theorem discovery_retains_the_original_snapshot_and_only_appends_owned_exposures
    (operationFrame : Nat) (observation : TemporaryPermissionsRuntime.ListingObservation)
    (before : State) :
    DiscoveryExtension operationFrame observation before
      (StateT.run (ExceptT.run (observeDiscovery operationFrame observation)) before).2 := by
  change DiscoveryExtension operationFrame observation before
    (StateT.run (ExceptT.run (before.creations.forM
      (observeDiscoveryReceipt before.environment operationFrame observation))) before).2
  exact discovery_receipts_extend_history operationFrame observation before before.creations
    (fun _ present => present) before (discovery_refl operationFrame observation before)

/-- The split refers to one occurrence of an original receipt, even if values
repeat. The original prefix ran successfully, the failing receipt returned the
same typed reason, and its complete initial state survives without a new frame. -/
theorem discovery_failure_retains_the_exact_original_receipt_prefix
    (operationFrame : Nat) (observation : TemporaryPermissionsRuntime.ListingObservation)
    (before after : State) (reason : Failure)
    (failed : StateT.run (ExceptT.run (observeDiscovery operationFrame observation)) before =
      (.error reason, after)) :
    ∃ (checked : List CreatedReceipt) (receipt : CreatedReceipt)
      (suffix : List CreatedReceipt) (middle : State),
      before.creations = checked ++ receipt :: suffix ∧
      StateT.run (ExceptT.run (checked.forM
        (observeDiscoveryReceipt before.environment operationFrame observation))) before = (.ok (), middle) ∧
      StateT.run (ExceptT.run
        (observeDiscoveryReceipt before.environment operationFrame observation receipt)) middle =
          (.error reason, after) ∧
      after = middle := by
  change StateT.run (ExceptT.run (before.creations.forM
    (observeDiscoveryReceipt before.environment operationFrame observation))) before =
      (.error reason, after) at failed
  obtain ⟨checked, receipt, suffix, middle, split, prefixRun, failedReceipt⟩ :=
    (ExceptState.forM_failure_iff_prefix
      (observeDiscoveryReceipt before.environment operationFrame observation)
      before.creations before after reason).mp failed
  exact ⟨checked, receipt, suffix, middle, split, prefixRun, failedReceipt,
    failed_discovery_receipt_retains_its_entire_initial_state before.environment
      operationFrame observation receipt middle after reason failedReceipt⟩

end CWE.TemporaryFileExecution
