import Vulnology.Mod.TemporaryPermissionsAdmission
import Vulnology.Theories.ExceptStateProperties
import Vulnology.CWE.TemporaryPermissionsCreationPreparation

/-! A newly recorded creation in an original admittedCreate execution requires
the original internally prepared admission to have succeeded. The exact guard
and continuation states are retained even when a later probe fails. No claim
yet identifies the new frame's payload with every preparation field. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

/-- Generalize the original source function once, then consume only its first
bind. The residual continuation is inferred from that original source equation;
no preparation action, duplicate suffix or alternate evaluator is defined. -/
private theorem original_creation_stops_or_has_the_same_guard_cut
    (before : State) (input : Creation) :
    (∃ reason, ∀ admission : Creation → CreationContext → Action Unit,
      StateT.run (ExceptT.run (createWithAdmission admission input)) before = (.error reason, before)) ∨
    ∃ prepared, ∃ continuation : Unit → Action Unit,
      CreationPreparation before input prepared ∧
      (fun admission => StateT.run (ExceptT.run (createWithAdmission admission input)) before) =
        (fun admission => StateT.run (ExceptT.run (admission input prepared >>= continuation)) before) := by
  suffices separated :
      (∃ reason,
        (fun admission : Creation → CreationContext → Action Unit =>
          StateT.run (ExceptT.run (createWithAdmission admission input)) before) =
            (fun _ => (.error reason, before))) ∨
      ∃ prepared, ∃ continuation : Unit → Action Unit,
        CreationPreparation before input prepared ∧
        (fun admission => StateT.run (ExceptT.run (createWithAdmission admission input)) before) =
          (fun admission => StateT.run (ExceptT.run (admission input prepared >>= continuation)) before) by
    rcases separated with ⟨reason, stopped⟩ | ⟨prepared, continuation, checked, factor⟩
    · exact Or.inl ⟨reason, fun admission => congrFun stopped admission⟩
    · exact Or.inr ⟨prepared, continuation, checked, factor⟩
  generalize original :
    (fun admission : Creation → CreationContext → Action Unit =>
      StateT.run (ExceptT.run (createWithAdmission admission input)) before) = computation
  conv at original =>
    lhs
    ext admission
    change StateT.run (ExceptT.run ((get : Action State) >>= _)) before
    rw [ExceptState.run_bind, ExceptState.run_get]
    dsimp only
  cases creatorFound : CheckedInput.require Failure.unknownCreator before.creator
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, ExceptState.run_lift, creatorFound]
      dsimp only
  case error reason =>
    exact Or.inl ⟨reason, original.symm⟩
  rename_i creator
  conv at original =>
    lhs
    ext admission
    rw [ExceptState.run_bind, atPath, ExceptState.run_bind, ExceptState.run_get]
    dsimp only
    rw [checkedScope, ExceptState.run_lift]
    dsimp only
  cases parentFound : TemporaryPermissionsRuntime.resolveResource before.environment before.version
      before.files.store input.directory
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [parentFound]
      rw [Except.mapError]
      dsimp only
  case error reason =>
    exact Or.inl ⟨Failure.scoped reason, original.symm⟩
  rename_i parent
  cases directoryAccepted : parent.node.body != .directory
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [directoryAccepted]
      simp only [Bool.false_eq_true, if_false, if_true]
  case true =>
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, ExceptState.run_throw]
      dsimp only
    exact Or.inl ⟨Failure.scoped (.file .notDirectory), original.symm⟩
  conv at original =>
    lhs
    ext admission
    rw [ExceptState.run_bind, ExceptState.run_pure]
    dsimp only
  cases schemeFound : CheckedInput.require (Failure.unknownCreationScheme input.id) input.scheme
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, ExceptState.run_lift, schemeFound]
      dsimp only
  case error reason =>
    exact Or.inl ⟨reason, original.symm⟩
  rename_i scheme
  cases modeFound : (creationMode scheme input.requested input.apiDefault input.umask).mapError
      (Failure.creationMode input.id)
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, ExceptState.run_lift, modeFound]
      dsimp only
  case error reason =>
    exact Or.inl ⟨reason, original.symm⟩
  rename_i mode
  cases groupFound : CheckedInput.require (Failure.unknownCreationGroup input.id) input.group
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, ExceptState.run_lift, groupFound]
      dsimp only
  case error reason =>
    exact Or.inl ⟨reason, original.symm⟩
  rename_i group
  cases ancestorsFound : TemporaryPermissionsRuntime.searchAncestors before.environment creator parent
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift, ancestorsFound]
      rw [Except.mapError]
      dsimp only
  case error reason =>
    exact Or.inl ⟨Failure.scoped reason, original.symm⟩
  rename_i ancestors
  cases searchFound : TemporaryPermissionsRuntime.configuredPermission before.environment creator parent .searchOrExecute
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift, searchFound]
      rw [Except.mapError]
      dsimp only
  case error reason =>
    exact Or.inl ⟨Failure.scoped reason, original.symm⟩
  rename_i search
  cases searchGranted : TemporaryPermissionsRuntime.requireGrant search
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift, searchGranted]
      rw [Except.mapError]
      dsimp only
  case error reason =>
    exact Or.inl ⟨Failure.scoped reason, original.symm⟩
  rename_i searchUnit
  cases searchUnit
  cases writeFound : TemporaryPermissionsRuntime.configuredPermission before.environment creator parent .write
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift, writeFound]
      rw [Except.mapError]
      dsimp only
  case error reason =>
    exact Or.inl ⟨Failure.scoped reason, original.symm⟩
  rename_i write
  cases writeGranted : TemporaryPermissionsRuntime.requireGrant write
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift, writeGranted]
      rw [Except.mapError]
      dsimp only
  case error reason =>
    exact Or.inl ⟨Failure.scoped reason, original.symm⟩
  rename_i writeUnit
  cases writeUnit
  cases freshControl : before.environment.controls.any (fun entry => entry.1 == input.id)
  all_goals
    conv at original =>
      lhs
      ext admission
      rw [freshControl]
      simp only [Bool.false_eq_true, if_false, if_true]
  case true =>
    conv at original =>
      lhs
      ext admission
      rw [ExceptState.run_bind, ExceptState.run_throw]
      dsimp only
    exact Or.inl ⟨Failure.preexistingControl input.id, original.symm⟩
  conv at original =>
    lhs
    ext admission
    rw [ExceptState.run_bind, ExceptState.run_pure]
    dsimp only
  conv at original =>
    lhs
    ext admission
    change StateT.run (ExceptT.run (admission input
      (⟨creator, group, parent, mode, scheme, write⟩ : CreationContext) >>= _)) before
  right
  refine ⟨⟨creator, group, parent, mode, scheme, write⟩, (fun (_ : Unit) => _), ?_, original.symm⟩
  exact ⟨creatorFound, parentFound, directoryAccepted, schemeFound, modeFound,
    groupFound, ⟨ancestors, ancestorsFound⟩, ⟨search, searchFound, searchGranted⟩,
    writeFound, writeGranted, freshControl⟩

/-- The guard and the original continuation are cuts of this actual run. The
same continuation factors every admission substitution under the original
checked preparation, so it is not selected after seeing a desired outcome.
The final outcome is arbitrary, including every retained first failure. -/
theorem new_created_frame_requires_the_original_successful_admission
    (input : Creation) (before after : State) (outcome : Except Failure Unit)
    (actual : StateT.run (ExceptT.run (admittedCreate input)) before = (outcome, after))
    (frame : Frame) (recent : frame ∈ after.frames.drop before.frames.length)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode)
    (created : frame.effect = .created creator group file directory mode) :
    ∃ prepared guardAfter, ∃ continuation : Unit → Action Unit,
      CreationPreparation before input prepared ∧
      (∀ admission : Creation → CreationContext → Action Unit,
        StateT.run (ExceptT.run (createWithAdmission admission input)) before =
          StateT.run (ExceptT.run (admission input prepared >>= continuation)) before) ∧
      StateT.run (ExceptT.run (admitCreation input prepared)) before = (.ok (), guardAfter) ∧
      StateT.run (ExceptT.run (continuation ())) guardAfter = (outcome, after) := by
  change StateT.run (ExceptT.run (createWithAdmission admitCreation input)) before = (outcome, after) at actual
  rcases original_creation_stops_or_has_the_same_guard_cut before input with
    ⟨reason, stopped⟩ | ⟨prepared, continuation, checked, factorEquation⟩
  · have sameState : before = after := congrArg Prod.snd ((stopped admitCreation).symm.trans actual)
    subst after
    simp at recent
  · have factor := fun admission => congrFun factorEquation admission
    have cut := (factor admitCreation).symm.trans actual
    cases guardRun : StateT.run (ExceptT.run (admitCreation input prepared)) before with
    | mk guardResult guardAfter =>
        cases guardResult with
        | error reason =>
            obtain ⟨stopped, prospective⟩ := failed_admission_stops_every_following_creation_continuation
              input prepared before guardAfter reason continuation guardRun
            have sameState : guardAfter = after := congrArg Prod.snd (stopped.symm.trans cut)
            obtain ⟨_, _, suffix, appended, planned⟩ := prospective
            have inSuffix : frame ∈ suffix := by
              simpa [← sameState, appended, List.drop_append_eq_append_drop] using recent
            obtain ⟨observation, effect⟩ := planned frame inSuffix
            exact False.elim ((prospective_record_is_not_an_actual_creation observation
              creator group file directory mode) (effect.symm.trans created))
        | ok guardUnit =>
            cases guardUnit
            have continued := (ExceptState.continue_after_success (admitCreation input prepared)
              continuation before guardAfter () guardRun).symm.trans cut
            exact ⟨prepared, guardAfter, continuation, checked, factor, guardRun, continued⟩

end CWE.TemporaryFileExecution
