import Vulnology.Theories.ExceptStateInvariantProperties
import Vulnology.CWE.TemporaryPermissionsDiscoveryProperties
import Vulnology.CWE.TemporaryPermissionsReadProperties
import Vulnology.CWE.TemporaryPermissionsAcquisitionProperties
import Vulnology.Mod.TemporaryPermissionsAdmission
import Vulnology.CWE.TemporaryPermissionsExecutionStages

/-! Principal roles of every retained result of the original executor.
The actor, optional creator and optional observer remain distinct. The original
store, environment, trace, version and command index may change. These laws
concern the retained State; historical frame snapshots are a separate obligation.
No evaluator, initial-state override or default principal is introduced. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Preserve all three original roles exactly, including absent optional roles. -/
def PrincipalIdentity (actor : Nat) (creator observer : Option Nat) (state : State) : Prop :=
  state.actor = actor ∧ state.creator = creator ∧ state.observer = observer

def SamePrincipals (before after : State) : Prop :=
  PrincipalIdentity before.actor before.creator before.observer after

theorem SamePrincipals.refl (state : State) : SamePrincipals state state := by
  exact ⟨rfl, rfl, rfl⟩

theorem SamePrincipals.trans {before middle after : State}
    (first : SamePrincipals before middle) (second : SamePrincipals middle after) :
    SamePrincipals before after := by
  exact ⟨second.1.trans first.1, second.2.1.trans first.2.1,
    second.2.2.trans first.2.2⟩

theorem same_snapshot_retains_original_principals (before after : State)
    (same : after.snapshot = before.snapshot) : SamePrincipals before after := by
  exact ⟨congrArg Snapshot.actor same, congrArg Snapshot.creator same,
    congrArg Snapshot.observer same⟩

/-- This update rule constrains only the three principal fields. -/
theorem principal_neutral_update_preserves_principals
    (origin : State) (update : State → State)
    (same : ∀ state, SamePrincipals state (update state)) :
    ExceptState.Preserves (SamePrincipals origin) (modify update : Action Unit) := by
  apply ExceptState.preserves_modify
  intro before valid
  exact valid.trans (same before)

/-- The original emit copies its snapshot and only appends its original frame. -/
theorem recording_effect_preserves_principals (origin : State) (effect : Effect) :
    ExceptState.Preserves (SamePrincipals origin) (emit effect) := by
  intro before valid
  rw [recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot]
  exact valid

/-- Factor the existing compiler-distributed branches without selecting or
copying their common continuation. This is ordinary function/if congruence. -/
private theorem original_if_bind (condition : Prop) [Decidable condition]
    (positive negative : Action Value) (continuation : Value → Action Another) :
    (if condition then positive >>= continuation else negative >>= continuation) =
      ((if condition then positive else negative) >>= continuation) := by
  exact ExceptState.if_bind condition positive negative continuation

private theorem path_lookup_preserves_principals (origin : State)
    (path : FileInformationRuntime.Path) :
    ExceptState.Preserves (SamePrincipals origin) (atPath path) := by
  unfold atPath
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  exact ExceptState.preserves_lift _ _

private theorem held_lookup_preserves_principals (origin : State) (number : Nat) :
    ExceptState.Preserves (SamePrincipals origin) (heldResource number) := by
  unfold heldResource
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun held => ?_)
  exact ExceptState.preserves_pure _ _

private theorem read_observation_preserves_principals (origin : State)
    (operation : Nat) (observation : TemporaryPermissionsRuntime.ReadObservation) :
    ExceptState.Preserves (SamePrincipals origin) (observeRead operation observation) := by
  intro before valid
  rcases read_observation_returns_the_original_failure_or_one_checked_exposure
    operation observation before with ⟨reason, failed⟩ | ⟨frame, _, _, _, _, emitted⟩
  · rw [failed]
    exact valid
  · rw [emitted]
    exact valid

private theorem discovery_observation_preserves_principals (origin : State)
    (operation : Nat) (observation : TemporaryPermissionsRuntime.ListingObservation) :
    ExceptState.Preserves (SamePrincipals origin) (observeDiscovery operation observation) := by
  intro before valid
  have extension := discovery_retains_the_original_snapshot_and_only_appends_owned_exposures
    operation observation before
  exact valid.trans (same_snapshot_retains_original_principals before _ extension.1)

private theorem acquisition_observation_preserves_principals (origin : State)
    (file : Resource) (creation acquisition : Nat) :
    ExceptState.Preserves (SamePrincipals origin)
      (observeAcquisition file creation acquisition) := by
  intro before valid
  have extension := acquisition_retains_the_original_snapshot_and_only_appends_checked_configurations
    file creation acquisition before
  exact valid.trans (same_snapshot_retains_original_principals before _ extension.1)

private theorem retained_read_preserves_principals (origin : State)
    (operationOrigin : OperationOrigin) (observation : TemporaryPermissionsRuntime.ReadObservation) :
    ExceptState.Preserves (SamePrincipals origin) (retainRead operationOrigin observation) := by
  unfold retainRead
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact principal_neutral_update_preserves_principals origin _ (fun _ => ⟨rfl, rfl, rfl⟩)
  · exact recording_effect_preserves_principals _ _

private theorem retained_listing_preserves_principals (origin : State)
    (operationOrigin : OperationOrigin) (observation : TemporaryPermissionsRuntime.ListingObservation) :
    ExceptState.Preserves (SamePrincipals origin) (retainListing operationOrigin observation) := by
  unfold retainListing
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact principal_neutral_update_preserves_principals origin _ (fun _ => ⟨rfl, rfl, rfl⟩)
  · exact recording_effect_preserves_principals _ _

private theorem discovery_probe_preserves_principals (origin : State) (directory : Resource) :
    ExceptState.Preserves (SamePrincipals origin) (probeDiscovery directory) := by
  unfold probeDiscovery
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observer => ?_)
  split
  · refine ExceptState.preserves_bind _ _ _ (recording_effect_preserves_principals _ _) (fun _ => ?_)
    exact ExceptState.preserves_pure _ _
  · exact ExceptState.preserves_throw _ _
  · refine ExceptState.preserves_bind _ _ _ (retained_listing_preserves_principals _ _ _) (fun operation => ?_)
    exact discovery_observation_preserves_principals _ _ _

private theorem read_probe_preserves_principals (origin : State) (file : Resource) :
    ExceptState.Preserves (SamePrincipals origin) (probeRead file) := by
  unfold probeRead
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observer => ?_)
  split
  · refine ExceptState.preserves_bind _ _ _ (recording_effect_preserves_principals _ _) (fun _ => ?_)
    exact ExceptState.preserves_pure _ _
  · exact ExceptState.preserves_throw _ _
  · refine ExceptState.preserves_bind _ _ _ (retained_read_preserves_principals _ _ _) (fun operation => ?_)
    exact read_observation_preserves_principals _ _ _

/-- An injected guard needs an explicit all-outcome identity premise. It may
still change other state fields or fail after committing its own effects. -/
theorem create_with_role_preserving_admission_preserves_principals
    (origin : State) (admission : Creation → CreationContext → Action Unit) (input : Creation)
    (guard : ∀ prepared, ExceptState.Preserves (SamePrincipals origin) (admission input prepared)) :
    ExceptState.Preserves (SamePrincipals origin) (createWithAdmission admission input) := by
  unfold createWithAdmission
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun creator => ?_)
  refine ExceptState.preserves_bind _ _ _ (path_lookup_preserves_principals _ _) (fun parent => ?_)
  dsimp only
  rw [original_if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun scheme => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun mode => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun group => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun _ => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun search => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun _ => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun write => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun _ => ?_)
  dsimp only
  rw [original_if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ (guard _) (fun _ => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun next => ?_)
  dsimp only
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact principal_neutral_update_preserves_principals origin _ (fun _ => ⟨rfl, rfl, rfl⟩)
  refine ExceptState.preserves_bind _ _ _ (path_lookup_preserves_principals _ _) (fun file => ?_)
  refine ExceptState.preserves_bind _ _ _ (path_lookup_preserves_principals _ _) (fun actualDirectory => ?_)
  dsimp only
  rw [original_if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ (recording_effect_preserves_principals _ _) (fun _ => ?_)
  refine ExceptState.preserves_bind _ _ _ (discovery_probe_preserves_principals _ _) (fun _ => ?_)
  exact read_probe_preserves_principals _ _

/-- The fixed guard is covered by its original full snapshot extension law. -/
theorem original_admission_preserves_principals (origin : State)
    (input : Creation) (prepared : CreationContext) :
    ExceptState.Preserves (SamePrincipals origin) (admitCreation input prepared) := by
  intro before valid
  have extension :=
    admission_preserves_all_original_execution_data_and_appends_only_prospective_records
      input prepared before
  exact valid.trans (same_snapshot_retains_original_principals before _ extension.1)

private theorem temporary_creation_preserves_principals (origin : State) (input : Creation) :
    ExceptState.Preserves (SamePrincipals origin) (createTemporary input) := by
  exact create_with_role_preserving_admission_preserves_principals origin _ input
    (fun _ => ExceptState.preserves_pure _ _)

private theorem admitted_creation_preserves_principals (origin : State) (input : Creation) :
    ExceptState.Preserves (SamePrincipals origin) (admittedCreate input) := by
  exact create_with_role_preserving_admission_preserves_principals origin _ input
    (fun prepared => original_admission_preserves_principals origin input prepared)

private theorem original_open_preserves_principals (origin : State)
    (path : FileInformationRuntime.Path) (number : Nat) (intent : OpenIntent) :
    ExceptState.Preserves (SamePrincipals origin) (openResource path number intent) := by
  unfold openResource
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (path_lookup_preserves_principals _ _) (fun resource => ?_)
  -- The original compiler places the complete outer continuation in both
  -- branches. Reach that same continuation through each actual prerequisite;
  -- all_goals below proves it once for an arbitrary returned creation value.
  split
  dsimp only
  rw [original_if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_pure _ _) (fun creation => ?_)
  rotate_left
  split
  · intro before valid
    rw [ExceptState.run_bind, ExceptState.run_throw]
    exact valid
  · intro before valid
    rw [ExceptState.run_bind, ExceptState.run_throw]
    exact valid
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_pure _ _) (fun _ => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun receipt => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_pure _ _) (fun creation => ?_)
  all_goals
    refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun _ => ?_)
    refine ExceptState.preserves_bind _ _ _ ?_ (fun permissions => ?_)
    · apply ExceptState.preserves_mapM
      intro action
      refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun permission => ?_)
      refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun _ => ?_)
      exact ExceptState.preserves_pure _ _
    dsimp only
    refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun files => ?_)
    refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
    · exact principal_neutral_update_preserves_principals origin _ (fun _ => ⟨rfl, rfl, rfl⟩)
    refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun handle => ?_)
    dsimp only
    rw [original_if_bind]
    refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
    · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
    refine ExceptState.preserves_bind _ _ _ (recording_effect_preserves_principals _ _) (fun acquisition => ?_)
    cases creation with
    | none => exact ExceptState.preserves_pure _ _
    | some frame => exact acquisition_observation_preserves_principals _ _ _ _

private theorem original_read_preserves_principals (origin : State) (number : Nat) :
    ExceptState.Preserves (SamePrincipals origin) (readHandle number) := by
  unfold readHandle
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (held_lookup_preserves_principals _ _) (fun file => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun opened => ?_)
  dsimp only
  rw [original_if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · exact ExceptState.preserves_if _ _ _ (ExceptState.preserves_throw _ _)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observation => ?_)
  refine ExceptState.preserves_bind _ _ _ (retained_read_preserves_principals _ _ _) (fun operation => ?_)
  exact read_observation_preserves_principals _ _ _

private theorem original_list_preserves_principals (origin : State) (number : Nat) :
    ExceptState.Preserves (SamePrincipals origin) (listHandle number) := by
  unfold listHandle
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_get _) (fun state => ?_)
  refine ExceptState.preserves_bind _ _ _ (held_lookup_preserves_principals _ _) (fun directory => ?_)
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun opened => ?_)
  dsimp only
  rw [original_if_bind]
  refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ?_)
  · split
    · exact ExceptState.preserves_throw _ _
    · exact ExceptState.preserves_pure _ _
  refine ExceptState.preserves_bind _ _ _ (ExceptState.preserves_lift _ _) (fun observation => ?_)
  refine ExceptState.preserves_bind _ _ _ (retained_listing_preserves_principals _ _ _) (fun operation => ?_)
  exact discovery_observation_preserves_principals _ _ _

/-- Both fixed modes preserve roles on every original command result. -/
theorem canonical_command_preserves_principals (origin : State)
    (mode : EvaluationMode) (next : Command) :
    ExceptState.Preserves (SamePrincipals origin) (canonicalCommand mode next) := by
  cases mode <;> cases next
  · exact temporary_creation_preserves_principals _ _
  · exact original_open_preserves_principals _ _ _ _
  · exact original_read_preserves_principals _ _
  · exact original_list_preserves_principals _ _
  · exact admitted_creation_preserves_principals _ _
  · exact original_open_preserves_principals _ _ _ _
  · exact original_read_preserves_principals _ _
  · exact original_list_preserves_principals _ _

/-- The loop is the original programUsing. Dispatch remains an explicit
premise; this theorem cannot seal a caller-supplied dispatcher as canonical. -/
theorem program_using_role_preserving_dispatch_preserves_principals
    (origin : State) (dispatch : Command → Action Unit) (commands : List Command)
    (each : ∀ next, ExceptState.Preserves (SamePrincipals origin) (dispatch next)) :
    ExceptState.Preserves (SamePrincipals origin) (programUsing dispatch commands) := by
  induction commands with
  | nil => exact ExceptState.preserves_pure _ _
  | cons next rest ih =>
      rw [program_using_cons]
      refine ExceptState.preserves_bind _ _ _ ?_ (fun _ => ih)
      unfold commandPhase
      refine ExceptState.preserves_bind _ _ _ (recording_effect_preserves_principals _ _) (fun _ => ?_)
      refine ExceptState.preserves_bind _ _ _ (each next) (fun _ => ?_)
      exact principal_neutral_update_preserves_principals origin _ (fun _ => ⟨rfl, rfl, rfl⟩)

/-- The original canonical request admits only an explicit actor. Creator and
observer remain exactly their request Options, including absent roles. Both
successful completion and every retained first failure satisfy the same result. -/
theorem canonical_ran_retains_original_request_principals
    (mode : EvaluationMode) (request : Request) (state : State) (outcome : Outcome)
    (ran : canonicalEvaluate mode request = .ran state outcome) :
    request.actor = some state.actor ∧
      state.creator = request.creator ∧ state.observer = request.observer := by
  rw [canonical_evaluation_uses_only_the_closed_mode_dispatch] at ran
  cases knownStore : request.store with
  | none => simp only [evaluateUsing, knownStore] at ran; cases ran
  | some store =>
      cases knownEnvironment : request.environment with
      | none => simp only [evaluateUsing, knownStore, knownEnvironment] at ran; cases ran
      | some environment =>
          cases knownActor : request.actor with
          | none => simp only [evaluateUsing, knownStore, knownEnvironment, knownActor] at ran; cases ran
          | some actor =>
              let started := initial store environment actor request.creator request.observer
              have preserved := program_using_role_preserving_dispatch_preserves_principals started
                (canonicalCommand mode) request.commands (canonical_command_preserves_principals started mode)
              have roles := preserved started (SamePrincipals.refl started)
              cases execution : StateT.run (ExceptT.run
                  (programUsing (canonicalCommand mode) request.commands)) started with
              | mk result after =>
                  rw [execution] at roles
                  change after.actor = actor ∧ after.creator = request.creator ∧
                    after.observer = request.observer at roles
                  have actual : (match result with
                      | .ok () => Result.ran after .done
                      | .error reason => .ran (finish after reason) (.error reason)) = .ran state outcome := by
                    simpa only [evaluateUsing, knownStore, knownEnvironment, knownActor, started, execution] using ran
                  cases result with
                  | ok value =>
                      cases value
                      cases actual
                      exact ⟨congrArg some roles.1.symm, roles.2.1, roles.2.2⟩
                  | error reason =>
                      cases actual
                      exact ⟨congrArg some roles.1.symm, roles.2.1, roles.2.2⟩

theorem canonical_actual_run_retains_original_request_principals
    (mode : EvaluationMode) (run : CanonicalActualRun mode) (state : State) (outcome : Outcome)
    (ran : run.result = .ran state outcome) :
    run.request.actor = some state.actor ∧
      state.creator = run.request.creator ∧ state.observer = run.request.observer := by
  exact canonical_ran_retains_original_request_principals mode run.request state outcome
    (run.actual.trans ran)

end CWE.TemporaryFileExecution
