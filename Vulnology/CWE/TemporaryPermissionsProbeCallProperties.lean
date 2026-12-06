import Vulnology.CWE.TemporaryPermissionsObservationProperties
import Vulnology.CWE.TemporaryPermissionsReadProperties
import Vulnology.CWE.TemporaryPermissionsDiscoveryProperties
import Vulnology.CWE.TemporaryPermissionsProbeCallContracts

/-! Actual probe-frame provenance over the original retained computations.
All final Except outcomes are admitted. Existing lower-origin and local
observer laws supply provenance and emissions; no permission or intent is
defaulted, and no Action, continuation, guard or evaluator is reconstructed. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

private def ProbeObservationFrame (frame : Frame) : Prop :=
  (∃ origin observation, frame.effect = .read origin observation) ∨
  (∃ origin observation, frame.effect = .listed origin observation) ∨
  (∃ decision, frame.effect = .exposed decision)

private theorem no_new_frame_of_unchanged_transcript
    (before after : State) (frame : Frame)
    (same : after.frames = before.frames)
    (added : frame ∈ after.frames.drop before.frames.length) : False := by
  rw [same, List.drop_length] at added
  exact List.not_mem_nil added

private theorem new_blocked_frame_is_not_an_observation
    (before after : State) (frame blocked : Frame) (probe : Probe)
    (reason : TemporaryPermissionsRuntime.Failure)
    (frames : after.frames = before.frames ++ [blocked])
    (effect : blocked.effect = .blocked probe reason)
    (added : frame ∈ after.frames.drop before.frames.length)
    (observed : ProbeObservationFrame frame) : False := by
  rw [frames, List.drop_left] at added
  have same := List.mem_singleton.mp added
  subst frame
  rcases observed with ⟨_, _, actual⟩ | ⟨_, _, actual⟩ | ⟨_, actual⟩ <;>
    rw [effect] at actual <;> cases actual

private theorem member_after_one_original_operation
    (before after : State) (frame operation : Frame) (suffix : List Frame)
    (frames : after.frames = (before.frames ++ [operation]) ++ suffix)
    (added : frame ∈ after.frames.drop before.frames.length) :
    frame = operation ∨ frame ∈ suffix := by
  have joined : after.frames = before.frames ++ (operation :: suffix) := by
    simpa only [List.append_assoc, List.singleton_append] using frames
  rw [joined, List.drop_left] at added
  exact List.mem_cons.mp added

private theorem read_emission_has_original_exposed_effect
    (operation : Nat) (observation : TemporaryPermissionsRuntime.ReadObservation)
    (before : State) (frame : Frame)
    (emission : ReadEmission operation observation before frame) :
    ∃ decision, frame.effect = .exposed decision := by
  rcases emission with ⟨_, _, _, _, _, _, _, _, _, exposed⟩
  exact ⟨_, exposed⟩

private theorem discovery_emission_has_original_exposed_effect
    (environment : Environment) (operation : Nat)
    (observation : TemporaryPermissionsRuntime.ListingObservation)
    (receipt : CreatedReceipt) (frame : Frame)
    (emission : DiscoveryEmission environment operation observation receipt frame) :
    ∃ decision, frame.effect = .exposed decision := by
  rcases emission with ⟨_, _, _, _, _, _, _, exposed⟩
  exact ⟨_, exposed⟩

/-- Invert only the original read-probe body. A new observed effect excludes
the original unknown-observer, blocked, and other lower-failure branches.
The successful branch keeps its original lower-origin proof and full return. -/
private theorem original_read_probe_call_for_new_observation
    (file : Resource) (before after : State) (outcome : Except Failure Unit)
    (frame : Frame)
    (actual : StateT.run (ExceptT.run (probeRead file)) before = (outcome, after))
    (added : frame ∈ after.frames.drop before.frames.length)
    (observed : ProbeObservationFrame frame) :
    ∃ observation operation retained,
      ReadProbeCall file before (outcome, after) observation operation retained ∧
      operation.effect = .read (.creationProbe .fileRead) observation ∧
      ∃ observer,
        CheckedInput.require Failure.unknownObserver before.observer = .ok observer ∧
        TemporaryPermissionsRuntime.ReadObservationOrigin
          before.environment observer file observation := by
  cases known : CheckedInput.require Failure.unknownObserver before.observer with
  | error reason =>
      have unchanged : (StateT.run (ExceptT.run (probeRead file)) before).2 = before := by
        simp only [probeRead, ExceptState.run_bind, ExceptState.run_get,
          ExceptState.run_lift, known]
      have same : after = before := (congrArg Prod.snd actual).symm.trans unchanged
      exact False.elim (no_new_frame_of_unchanged_transcript before after frame
        (congrArg State.frames same) added)
  | ok observer =>
      cases lower : TemporaryPermissionsRuntime.readFile before.environment observer file with
      | error reason =>
          cases reason
          case denied subject node action =>
            let blocked : Frame := ⟨before.frames.length, before.commandIndex,
              before.snapshot, .blocked .fileRead (.denied subject node action)⟩
            have blockedRun : StateT.run (ExceptT.run (probeRead file)) before =
                (.ok (), {before with frames := before.frames ++ [blocked]}) := by
              simp only [probeRead, ExceptState.run_bind, ExceptState.run_get,
                ExceptState.run_lift, known, lower, ExceptState.run_pure,
                recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot,
                blocked]
            have frames : after.frames = before.frames ++ [blocked] :=
              (congrArg (fun returned : Except Failure Unit × State => returned.2.frames)
                (blockedRun.symm.trans actual)).symm
            exact False.elim (new_blocked_frame_is_not_an_observation before after frame
              blocked .fileRead (.denied subject node action) frames rfl added observed)
          all_goals
            have unchanged : (StateT.run (ExceptT.run (probeRead file)) before).2 = before := by
              simp only [probeRead, ExceptState.run_bind, ExceptState.run_get,
                ExceptState.run_lift, known, lower, ExceptState.run_throw]
            have same : after = before := (congrArg Prod.snd actual).symm.trans unchanged
            exact False.elim (no_new_frame_of_unchanged_transcript before after frame
              (congrArg State.frames same) added)
      | ok observation =>
          let traced : State := {before with files := {before.files with trace :=
            before.files.trace ++ [.read observation.permission.actor observation.artifact]}}
          let operation : Frame := ⟨before.frames.length, before.commandIndex,
            traced.snapshot, .read (.creationProbe .fileRead) observation⟩
          let retained : State := {traced with frames := before.frames ++ [operation]}
          have retainedRun : StateT.run (ExceptT.run
              (retainRead (.creationProbe .fileRead) observation)) before =
                (.ok operation.number, retained) := by
            rfl
          have sequenced : StateT.run (ExceptT.run (probeRead file)) before =
              StateT.run (ExceptT.run (observeRead operation.number observation)) retained := by
            simp only [probeRead, ExceptState.run_bind, ExceptState.run_get,
              ExceptState.run_lift, known, lower, retainedRun]
          have observerRun := sequenced.symm.trans actual
          have provenance :=
            TemporaryPermissionsRuntime.successful_read_retains_original_lower_provenance
              before.environment observer file observation lower
          exact ⟨observation, operation, retained,
            ⟨observer, known, lower, retainedRun, rfl, observerRun⟩,
            rfl, observer, rfl, provenance⟩

/-- The listing branch keeps the original captured environment and receipt
loop. No condition on its later outcome or number of exposures is imposed. -/
private theorem original_discovery_probe_call_for_new_observation
    (directory : Resource) (before after : State) (outcome : Except Failure Unit)
    (frame : Frame)
    (actual : StateT.run (ExceptT.run (probeDiscovery directory)) before = (outcome, after))
    (added : frame ∈ after.frames.drop before.frames.length)
    (observed : ProbeObservationFrame frame) :
    ∃ observation operation retained,
      DiscoveryProbeCall directory before (outcome, after) observation operation retained ∧
      operation.effect = .listed (.creationProbe .parentDiscovery) observation ∧
      ∃ observer,
        CheckedInput.require Failure.unknownObserver before.observer = .ok observer ∧
        TemporaryPermissionsRuntime.ListingObservationOrigin
          before.environment observer directory observation := by
  cases known : CheckedInput.require Failure.unknownObserver before.observer with
  | error reason =>
      have unchanged : (StateT.run (ExceptT.run (probeDiscovery directory)) before).2 = before := by
        simp only [probeDiscovery, ExceptState.run_bind, ExceptState.run_get,
          ExceptState.run_lift, known]
      have same : after = before := (congrArg Prod.snd actual).symm.trans unchanged
      exact False.elim (no_new_frame_of_unchanged_transcript before after frame
        (congrArg State.frames same) added)
  | ok observer =>
      cases lower : TemporaryPermissionsRuntime.listDirectory before.environment observer directory with
      | error reason =>
          cases reason
          case denied subject node action =>
            let blocked : Frame := ⟨before.frames.length, before.commandIndex,
              before.snapshot, .blocked .parentDiscovery (.denied subject node action)⟩
            have blockedRun : StateT.run (ExceptT.run (probeDiscovery directory)) before =
                (.ok (), {before with frames := before.frames ++ [blocked]}) := by
              simp only [probeDiscovery, ExceptState.run_bind, ExceptState.run_get,
                ExceptState.run_lift, known, lower, ExceptState.run_pure,
                recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot,
                blocked]
            have frames : after.frames = before.frames ++ [blocked] :=
              (congrArg (fun returned : Except Failure Unit × State => returned.2.frames)
                (blockedRun.symm.trans actual)).symm
            exact False.elim (new_blocked_frame_is_not_an_observation before after frame
              blocked .parentDiscovery (.denied subject node action) frames rfl added observed)
          all_goals
            have unchanged : (StateT.run (ExceptT.run (probeDiscovery directory)) before).2 = before := by
              simp only [probeDiscovery, ExceptState.run_bind, ExceptState.run_get,
                ExceptState.run_lift, known, lower, ExceptState.run_throw]
            have same : after = before := (congrArg Prod.snd actual).symm.trans unchanged
            exact False.elim (no_new_frame_of_unchanged_transcript before after frame
              (congrArg State.frames same) added)
      | ok observation =>
          let traced : State := {before with files := {before.files with trace :=
            before.files.trace ++ [.listed observation.permission.actor observation.artifact]}}
          let operation : Frame := ⟨before.frames.length, before.commandIndex,
            traced.snapshot, .listed (.creationProbe .parentDiscovery) observation⟩
          let retained : State := {traced with frames := before.frames ++ [operation]}
          have retainedRun : StateT.run (ExceptT.run
              (retainListing (.creationProbe .parentDiscovery) observation)) before =
                (.ok operation.number, retained) := by
            rfl
          have sequenced : StateT.run (ExceptT.run (probeDiscovery directory)) before =
              StateT.run (ExceptT.run (observeDiscovery operation.number observation)) retained := by
            simp only [probeDiscovery, ExceptState.run_bind, ExceptState.run_get,
              ExceptState.run_lift, known, lower, retainedRun]
          have observerRun := sequenced.symm.trans actual
          have provenance :=
            TemporaryPermissionsRuntime.successful_listing_retains_original_lower_provenance
              before.environment observer directory observation lower
          exact ⟨observation, operation, retained,
            ⟨observer, known, lower, retainedRun, rfl, observerRun⟩,
            rfl, observer, rfl, provenance⟩

private theorem read_probe_call_has_only_its_original_local_exposures
    (file : Resource) (before after : State) (outcome : Except Failure Unit)
    (observation : TemporaryPermissionsRuntime.ReadObservation)
    (operation : Frame) (retained : State)
    (packet : ReadProbeCall file before (outcome, after) observation operation retained) :
    ∃ suffix, after.frames = (before.frames ++ [operation]) ++ suffix ∧
      ∀ frame ∈ suffix, ReadEmission operation.number observation retained frame := by
  rcases packet with ⟨_, _, _, _, appended, observerRun⟩
  have localReturn :=
    read_observation_returns_the_original_failure_or_one_checked_exposure
      operation.number observation retained
  rw [observerRun] at localReturn
  rcases localReturn with ⟨reason, failed⟩ |
    ⟨frame, _, _, _, emission, emitted⟩
  · have same : after = retained := congrArg Prod.snd failed
    refine ⟨[], ?_, ?_⟩
    · simp only [same, appended, List.append_nil]
    · intro frame member
      exact False.elim (List.not_mem_nil member)
  · have same : after = {retained with frames := retained.frames ++ [frame]} :=
      congrArg Prod.snd emitted
    refine ⟨[frame], ?_, ?_⟩
    · simp only [same, appended]
    · intro selected member
      have sameFrame := List.mem_singleton.mp member
      subst selected
      exact emission

private theorem discovery_probe_call_has_only_its_original_local_exposures
    (directory : Resource) (before after : State) (outcome : Except Failure Unit)
    (observation : TemporaryPermissionsRuntime.ListingObservation)
    (operation : Frame) (retained : State)
    (packet : DiscoveryProbeCall directory before (outcome, after) observation operation retained) :
    ∃ suffix, after.frames = (before.frames ++ [operation]) ++ suffix ∧
      ∀ frame ∈ suffix, ∃ receipt ∈ retained.creations,
        DiscoveryEmission retained.environment operation.number observation receipt frame := by
  rcases packet with ⟨_, _, _, _, appended, observerRun⟩
  have extension := discovery_retains_the_original_snapshot_and_only_appends_owned_exposures
    operation.number observation retained
  rw [observerRun] at extension
  rcases extension with ⟨_, _, suffix, frames, _, emissions⟩
  refine ⟨suffix, ?_, ?_⟩
  · simpa only [appended] using frames
  · intro frame member
    exact (emissions frame member).2.2

/-- A newly retained real read frame identifies its exact original observer,
lower read, retained intermediate state and complete later observer return. -/
theorem probe_read_new_read_frame_has_original_call
    (file : Resource) (before after : State) (outcome : Except Failure Unit)
    (operation : Frame) (observation : TemporaryPermissionsRuntime.ReadObservation)
    (actual : StateT.run (ExceptT.run (probeRead file)) before = (outcome, after))
    (added : operation ∈ after.frames.drop before.frames.length)
    (effect : operation.effect = .read (.creationProbe .fileRead) observation) :
    ∃ retained, ReadProbeCall file before (outcome, after) observation operation retained := by
  obtain ⟨originalObservation, originalOperation, retained, packet, originalEffect, _⟩ :=
    original_read_probe_call_for_new_observation file before after outcome operation actual added
      (Or.inl ⟨_, _, effect⟩)
  obtain ⟨suffix, frames, emissions⟩ :=
    read_probe_call_has_only_its_original_local_exposures file before after outcome
      originalObservation originalOperation retained packet
  rcases member_after_one_original_operation before after operation originalOperation suffix frames added with
    same | later
  · subst operation
    rw [originalEffect] at effect
    have sameObservation := (Effect.read.inj effect).2
    subst observation
    exact ⟨retained, packet⟩
  · obtain ⟨decision, exposed⟩ := read_emission_has_original_exposed_effect
      originalOperation.number originalObservation retained operation (emissions operation later)
    rw [exposed] at effect
    cases effect

/-- The corresponding listing frame retains its actual original lower list
and complete original receipt-loop result, including a later failure. -/
theorem probe_discovery_new_listing_frame_has_original_call
    (directory : Resource) (before after : State) (outcome : Except Failure Unit)
    (operation : Frame) (observation : TemporaryPermissionsRuntime.ListingObservation)
    (actual : StateT.run (ExceptT.run (probeDiscovery directory)) before = (outcome, after))
    (added : operation ∈ after.frames.drop before.frames.length)
    (effect : operation.effect = .listed (.creationProbe .parentDiscovery) observation) :
    ∃ retained, DiscoveryProbeCall directory before (outcome, after) observation operation retained := by
  obtain ⟨originalObservation, originalOperation, retained, packet, originalEffect, _⟩ :=
    original_discovery_probe_call_for_new_observation directory before after outcome operation actual added
      (Or.inr (Or.inl ⟨_, _, effect⟩))
  obtain ⟨suffix, frames, emissions⟩ :=
    discovery_probe_call_has_only_its_original_local_exposures directory before after outcome
      originalObservation originalOperation retained packet
  rcases member_after_one_original_operation before after operation originalOperation suffix frames added with
    same | later
  · subst operation
    rw [originalEffect] at effect
    have sameObservation := (Effect.listed.inj effect).2
    subst observation
    exact ⟨retained, packet⟩
  · obtain ⟨receipt, _, emission⟩ := emissions operation later
    obtain ⟨decision, exposed⟩ := discovery_emission_has_original_exposed_effect
      retained.environment originalOperation.number originalObservation receipt operation emission
    rw [exposed] at effect
    cases effect

/-- Every newly retained read exposure is joined to the real lower read and
the same actual local ReadEmission. A known false intent remains unchanged. -/
theorem probe_read_new_exposure_has_original_call
    (file : Resource) (before after : State) (outcome : Except Failure Unit)
    (frame : Frame) (decision : ExposureDecision)
    (actual : StateT.run (ExceptT.run (probeRead file)) before = (outcome, after))
    (added : frame ∈ after.frames.drop before.frames.length)
    (effect : frame.effect = .exposed decision) :
    ∃ observation operation retained,
      ReadProbeCall file before (outcome, after) observation operation retained ∧
      ReadEmission operation.number observation retained frame := by
  obtain ⟨observation, operation, retained, packet, originalEffect, _⟩ :=
    original_read_probe_call_for_new_observation file before after outcome frame actual added
      (Or.inr (Or.inr ⟨decision, effect⟩))
  obtain ⟨suffix, frames, emissions⟩ :=
    read_probe_call_has_only_its_original_local_exposures file before after outcome
      observation operation retained packet
  rcases member_after_one_original_operation before after frame operation suffix frames added with
    same | later
  · subst frame
    rw [originalEffect] at effect
    cases effect
  · exact ⟨observation, operation, retained, packet, emissions frame later⟩

/-- Every retained discovery exposure keeps its actual original lower list,
the captured receipt set and the original checked DiscoveryEmission, even
when a later receipt returns an error after this exposure was retained. -/
theorem probe_discovery_new_exposure_has_original_call
    (directory : Resource) (before after : State) (outcome : Except Failure Unit)
    (frame : Frame) (decision : ExposureDecision)
    (actual : StateT.run (ExceptT.run (probeDiscovery directory)) before = (outcome, after))
    (added : frame ∈ after.frames.drop before.frames.length)
    (effect : frame.effect = .exposed decision) :
    ∃ observation operation retained,
      DiscoveryProbeCall directory before (outcome, after) observation operation retained ∧
      ∃ receipt ∈ retained.creations,
        DiscoveryEmission retained.environment operation.number observation receipt frame := by
  obtain ⟨observation, operation, retained, packet, originalEffect, _⟩ :=
    original_discovery_probe_call_for_new_observation directory before after outcome frame actual added
      (Or.inr (Or.inr ⟨decision, effect⟩))
  obtain ⟨suffix, frames, emissions⟩ :=
    discovery_probe_call_has_only_its_original_local_exposures directory before after outcome
      observation operation retained packet
  rcases member_after_one_original_operation before after frame operation suffix frames added with
    same | later
  · subst frame
    rw [originalEffect] at effect
    cases effect
  · exact ⟨observation, operation, retained, packet, emissions frame later⟩

end CWE.TemporaryFileExecution
