import Vulnology.CWE.TemporaryPermissionsExecutionCore
import Vulnology.Theories.ExceptStateInvariantProperties

/-! Complete local results of the original observeRead action. A supplied
observation need not be canonical: these rules preserve the original checks,
returned error and single emitted frame without asserting approval. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Every premise is an original lookup or action result. The supplied
permission and intent are retained exactly; an explicit false intent is legal
local evidence and is not promoted to an approved exposure. -/
def ReadEmission (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ReadObservation)
    (before : State) (frame : Frame) : Prop :=
  ∃ (receipt : CreatedReceipt) (parent : Resource)
      (permission : TemporaryPermissionsRuntime.PermissionObservation) (intended : Bool),
    creationReceipt before observation.resource = .ok receipt ∧
    StateT.run (ExceptT.run (actualParent observation.resource)) before = (.ok parent, before) ∧
    unique .missingParentSearch .ambiguousParentSearch parent
      (observation.ancestors.map fun ancestor => (ancestor.resource, ancestor.permission)) =
        .ok permission ∧
    TemporaryPermissionsRuntime.requireGrant permission = .ok () ∧
    TemporaryPermissionsRuntime.intendedExposure before.environment observation.permission.actor
      observation.resource (.access .read) = .ok intended ∧
    frame.effect = .exposed ⟨observation.resource, parent, receipt.frame, operationFrame,
      observation.permission.actor, permission, .access .read, intended⟩

/-- Failure returns its original reason and complete initial state. Success
returns precisely one original frame, including its full snapshot and indices. -/
def ReadObservationReturn (operationFrame : Nat)
    (observation : TemporaryPermissionsRuntime.ReadObservation)
    (before : State) (returned : Except Failure Unit × State) : Prop :=
  (∃ reason, returned = (.error reason, before)) ∨
    ∃ frame,
      frame.number = before.frames.length ∧ frame.command = before.commandIndex ∧
      frame.snapshot = before.snapshot ∧ ReadEmission operationFrame observation before frame ∧
      returned = (.ok (), {before with frames := before.frames ++ [frame]})

private theorem actual_parent_retains_the_entire_initial_state
    (file : Resource) (before : State) :
    (StateT.run (ExceptT.run (actualParent file)) before).2 = before := by
  let invariant := fun state : State => state = before
  have retained : ExceptState.Preserves invariant (actualParent file) := by
    unfold actualParent
    apply ExceptState.preserves_bind
    · exact ExceptState.preserves_lift invariant _
    · intro parentId
      dsimp only
      split
      · exact ExceptState.preserves_throw invariant Failure.inconsistentParent
      · apply ExceptState.preserves_bind
        · exact ExceptState.preserves_pure invariant PUnit.unit
        · intro _
          apply ExceptState.preserves_bind
          · unfold atPath
            apply ExceptState.preserves_bind
            · exact ExceptState.preserves_get invariant
            · intro state
              exact ExceptState.preserves_lift invariant _
          · intro parent
            dsimp only
            split
            · exact ExceptState.preserves_throw invariant Failure.inconsistentParent
            · exact ExceptState.preserves_pure invariant parent
  exact retained before rfl

/-- The result is complete, including failures. No lower read, current-file
snapshot, configured directory permission or canonical observation is assumed. -/
theorem read_observation_returns_the_original_failure_or_one_checked_exposure
    (operationFrame : Nat) (observation : TemporaryPermissionsRuntime.ReadObservation)
    (before : State) :
    ReadObservationReturn operationFrame observation before
      (StateT.run (ExceptT.run (observeRead operationFrame observation)) before) := by
  cases receiptFound : creationReceipt before observation.resource with
  | error reason =>
      left
      refine ⟨reason, ?_⟩
      simp [observeRead, receiptFound,
        ExceptState.run_bind, ExceptState.run_get, ExceptState.run_lift]
  | ok receipt =>
      cases parentRun : StateT.run (ExceptT.run (actualParent observation.resource)) before with
      | mk parentResult parentAfter =>
          have retained := actual_parent_retains_the_entire_initial_state observation.resource before
          rw [parentRun] at retained
          change parentAfter = before at retained
          subst parentAfter
          cases parentResult with
          | error reason =>
              left
              refine ⟨reason, ?_⟩
              simp [observeRead, receiptFound, parentRun,
                ExceptState.run_bind, ExceptState.run_get, ExceptState.run_lift]
          | ok parent =>
              cases permissionFound : unique .missingParentSearch .ambiguousParentSearch parent
                  (observation.ancestors.map fun ancestor => (ancestor.resource, ancestor.permission)) with
              | error reason =>
                  left
                  refine ⟨reason, ?_⟩
                  simp [observeRead, receiptFound, parentRun, permissionFound,
                    ExceptState.run_bind, ExceptState.run_get, ExceptState.run_lift]
              | ok permission =>
                  cases granted : TemporaryPermissionsRuntime.requireGrant permission with
                  | error reason =>
                      left
                      refine ⟨.scoped reason, ?_⟩
                      simp [observeRead, receiptFound, parentRun, permissionFound, granted,
                        checkedScope, Except.mapError, ExceptState.run_bind,
                        ExceptState.run_get, ExceptState.run_lift]
                  | ok grantedUnit =>
                      cases grantedUnit
                      cases intended : TemporaryPermissionsRuntime.intendedExposure before.environment
                          observation.permission.actor observation.resource (.access .read) with
                      | error reason =>
                          left
                          refine ⟨.scoped reason, ?_⟩
                          simp [observeRead, receiptFound, parentRun, permissionFound, granted,
                            intended, checkedScope, Except.mapError, ExceptState.run_bind,
                            ExceptState.run_get, ExceptState.run_lift]
                      | ok intent =>
                          let frame : Frame := ⟨before.frames.length, before.commandIndex, before.snapshot,
                            .exposed ⟨observation.resource, parent, receipt.frame, operationFrame,
                              observation.permission.actor, permission, .access .read, intent⟩⟩
                          right
                          refine ⟨frame, rfl, rfl, rfl,
                            ⟨receipt, parent, permission, intent, receiptFound, parentRun,
                              permissionFound, granted, intended, rfl⟩, ?_⟩
                          simp [observeRead, receiptFound, parentRun, permissionFound, granted,
                            intended, checkedScope, frame, Except.mapError, ExceptState.run_bind,
                            ExceptState.run_get, ExceptState.run_lift, ExceptState.run_pure, Except.map,
                            recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot]

theorem failed_read_observation_retains_its_entire_initial_state
    (operationFrame : Nat) (observation : TemporaryPermissionsRuntime.ReadObservation)
    (before after : State) (reason : Failure)
    (failed : StateT.run (ExceptT.run (observeRead operationFrame observation)) before =
      (.error reason, after)) : after = before := by
  have original :=
    read_observation_returns_the_original_failure_or_one_checked_exposure operationFrame observation before
  rw [failed] at original
  rcases original with ⟨originalReason, retained⟩ | ⟨frame, _, _, _, _, emitted⟩
  · exact congrArg Prod.snd retained
  · cases emitted

end CWE.TemporaryFileExecution
