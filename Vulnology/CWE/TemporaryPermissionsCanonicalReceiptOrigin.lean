import Vulnology.CWE.TemporaryPermissionsCommandFrameProperties
import Vulnology.CWE.TemporaryPermissionsCreationCommitProperties

/-! Each retained canonical receipt identifies its own original admitted creation occurrence. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

private def SourceCreation (next : Command) (before : State) (frame : Frame)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode) : Prop :=
  ∃ (input : Creation) (creationBefore creationAfter : State) (outcome : Except Failure Unit),
    next = .create input ∧
    StateT.run (ExceptT.run (emit (.attempt .create))) before =
      (.ok before.frames.length, creationBefore) ∧
    StateT.run (ExceptT.run (admittedCreate input)) creationBefore = (outcome, creationAfter) ∧
    frame ∈ creationAfter.frames.drop creationBefore.frames.length ∧
    AdmittedCreationCommit input creationBefore creationAfter outcome frame creator group file directory mode

private theorem phase_created_frame_has_original_source
    (next : Command) (before after : State) (outcome : Except Failure Unit)
    (actual : StateT.run (ExceptT.run
      (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) next)) before = (outcome, after))
    (frame : Frame) (member : frame ∈ after.frames)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode)
    (created : frame.effect = .created creator group file directory mode) :
    frame ∈ before.frames ∨ SourceCreation next before frame creator group file directory mode := by
  let attempt : Frame := ⟨before.frames.length, before.commandIndex, before.snapshot, .attempt next.kind⟩
  let attempted : State := {before with frames := before.frames ++ [attempt]}
  have attemptRun : StateT.run (ExceptT.run (emit (.attempt next.kind))) before =
      (.ok before.frames.length, attempted) := by rfl
  rw [commandPhase, ExceptState.run_bind, attemptRun] at actual
  dsimp only [] at actual
  cases dispatchedRun : StateT.run (ExceptT.run
      (canonicalCommand .requireIntendedTemporaryAuthority next)) attempted with
  | mk dispatchOutcome dispatched =>
    have sameFrames : after.frames = dispatched.frames := by
      rw [ExceptState.run_bind, dispatchedRun] at actual
      cases dispatchOutcome with
      | error reason => exact (congrArg (fun returned => returned.2.frames) actual).symm
      | ok value =>
        cases value
        change (.ok (), {dispatched with commandIndex := dispatched.commandIndex + 1}) =
          (outcome, after) at actual
        exact (congrArg (fun returned => returned.2.frames) actual).symm
    have retained : frame ∈ dispatched.frames := by rw [← sameFrames]; exact member
    by_cases old : frame ∈ attempted.frames
    · left
      change frame ∈ before.frames ++ [attempt] at old
      rcases List.mem_append.mp old with earlier | added
      · exact earlier
      · have same := List.mem_singleton.mp added
        subst frame
        change Effect.attempt next.kind = .created creator group file directory mode at created
        cases created
    · right
      cases next with
      | create input =>
        change StateT.run (ExceptT.run (admittedCreate input)) attempted =
          (dispatchOutcome, dispatched) at dispatchedRun
        have extension := admitted_creation_retains_frame_prefix attempted input attempted
          (FrameExtension.refl _ attempted)
        rw [dispatchedRun] at extension
        have recent := new_member_of_frame_extension extension frame retained old
        exact ⟨input, attempted, dispatched, dispatchOutcome, rfl, attemptRun,
          dispatchedRun, recent,
          new_created_frame_is_the_exact_original_admitted_commit input attempted dispatched
            dispatchOutcome dispatchedRun frame recent creator group file directory mode created⟩
      | «open» path number intent =>
        have extension := noncreation_command_appends_no_creation (.open path number intent) (by simp [Command.kind]) attempted
        rw [dispatchedRun] at extension
        exact False.elim (old (created_member_before_noncreation_extension extension frame retained
          creator group file directory mode created))
      | read number =>
        have extension := noncreation_command_appends_no_creation (.read number) (by simp [Command.kind]) attempted
        rw [dispatchedRun] at extension
        exact False.elim (old (created_member_before_noncreation_extension extension frame retained
          creator group file directory mode created))
      | list number =>
        have extension := noncreation_command_appends_no_creation (.list number) (by simp [Command.kind]) attempted
        rw [dispatchedRun] at extension
        exact False.elim (old (created_member_before_noncreation_extension extension frame retained
          creator group file directory mode created))

private def CreationOccurrence (commands : List Command) (before : State) (frame : Frame)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode) : Prop :=
  ∃ («prefix» : List Command) (input : Creation) (suffix : List Command)
      (prefixAfter creationBefore creationAfter : State) (outcome : Except Failure Unit),
    commands = «prefix» ++ Command.create input :: suffix ∧
    StateT.run (ExceptT.run
      (programUsing (canonicalCommand .requireIntendedTemporaryAuthority) «prefix»)) before = (.ok (), prefixAfter) ∧
    StateT.run (ExceptT.run (emit (.attempt .create))) prefixAfter =
      (.ok prefixAfter.frames.length, creationBefore) ∧
    StateT.run (ExceptT.run (admittedCreate input)) creationBefore = (outcome, creationAfter) ∧
    frame ∈ creationAfter.frames.drop creationBefore.frames.length ∧
    AdmittedCreationCommit input creationBefore creationAfter outcome frame creator group file directory mode

private theorem program_created_frame_has_original_occurrence
    (commands : List Command) (before after : State) (outcome : Except Failure Unit)
    (actual : StateT.run (ExceptT.run
      (programUsing (canonicalCommand .requireIntendedTemporaryAuthority) commands)) before = (outcome, after))
    (frame : Frame) (member : frame ∈ after.frames)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode)
    (created : frame.effect = .created creator group file directory mode) :
    frame ∈ before.frames ∨ CreationOccurrence commands before frame creator group file directory mode := by
  induction commands generalizing before after outcome with
  | nil =>
    rw [program_using_nil] at actual
    have same : before.frames = after.frames :=
      congrArg (fun returned => returned.2.frames) actual
    left
    rw [same]
    exact member
  | cons next rest ih =>
    rw [program_using_cons, ExceptState.run_bind] at actual
    cases firstRun : StateT.run (ExceptT.run
        (commandPhase (canonicalCommand .requireIntendedTemporaryAuthority) next)) before with
    | mk firstOutcome middle =>
      rw [firstRun] at actual
      have locateCurrent : frame ∈ middle.frames →
          frame ∈ before.frames ∨ CreationOccurrence (next :: rest) before frame creator group file directory mode := by
        intro retained
        rcases phase_created_frame_has_original_source next before middle firstOutcome firstRun
          frame retained creator group file directory mode created with old | source
        · exact Or.inl old
        · rcases source with ⟨input, creationBefore, creationAfter, creationOutcome,
            sameCommand, attemptRun, creationRun, recent, commit⟩
          subst next
          exact Or.inr ⟨[], input, rest, before, creationBefore, creationAfter,
            creationOutcome, rfl, rfl, attemptRun, creationRun, recent, commit⟩
      cases firstOutcome with
      | error reason =>
        have same : middle.frames = after.frames :=
          congrArg (fun returned => returned.2.frames) actual
        apply locateCurrent
        rw [same]
        exact member
      | ok value =>
        cases value
        rcases ih middle after outcome actual member with old | later
        · exact locateCurrent old
        · rcases later with ⟨«prefix», input, suffix, prefixAfter, creationBefore,
            creationAfter, creationOutcome, split, prefixRun, attemptRun, creationRun, recent, commit⟩
          right
          refine ⟨next :: «prefix», input, suffix, prefixAfter, creationBefore,
            creationAfter, creationOutcome, ?_, ?_, attemptRun, creationRun, recent, commit⟩
          · simpa only [List.cons_append] using congrArg (List.cons next) split
          · exact (program_using_cons_success (canonicalCommand .requireIntendedTemporaryAuthority)
              next «prefix» before middle firstRun).trans prefixRun

private theorem receipt_has_original_frame (state : State) (receipt : CreatedReceipt)
    (present : receipt ∈ state.creations) :
    ∃ frame ∈ state.frames, frame.number = receipt.frame ∧
      frame.effect = .created receipt.creator receipt.group receipt.file receipt.directory receipt.mode := by
  unfold State.creations at present
  obtain ⟨frame, member, selected⟩ := List.mem_filterMap.mp present
  cases effect : frame.effect <;> simp only [effect, Option.some.injEq, reduceCtorEq] at selected
  cases selected
  exact ⟨frame, member, rfl, effect⟩

private theorem created_member_before_finish (state : State) (reason : Failure)
    (frame : Frame) (member : frame ∈ (finish state reason).frames)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode)
    (created : frame.effect = .created creator group file directory mode) : frame ∈ state.frames := by
  rw [failure_appends_the_original_reason_after_every_committed_frame] at member
  rcases List.mem_append.mp member with old | added
  · exact old
  · have same := List.mem_singleton.mp added
    subst frame
    cases created

/-- A receipt retained by the fixed admitted canonical evaluator comes from
its own actual admitted creation occurrence. Final failure is allowed. -/
theorem canonical_receipt_has_its_own_original_admitted_commit
    (run : SafeActualRun) (final : State) (outerOutcome : Outcome)
    (actualResult : run.result = .ran final outerOutcome)
    (receipt : CreatedReceipt) (present : receipt ∈ final.creations) :
    ∃ (store : FileInformationRuntime.Store) (environment : Environment) (actor : Nat)
      («prefix» : List Command) (input : Creation) (suffix : List Command)
      (prefixAfter creationBefore creationAfter : State)
      (creationOutcome : Except Failure Unit) (frame : Frame),
      run.request.store = some store ∧ run.request.environment = some environment ∧
      run.request.actor = some actor ∧
      run.request.commands = «prefix» ++ Command.create input :: suffix ∧
      StateT.run (ExceptT.run
        (programUsing (canonicalCommand .requireIntendedTemporaryAuthority) «prefix»))
        (initial store environment actor run.request.creator run.request.observer) =
          (.ok (), prefixAfter) ∧
      StateT.run (ExceptT.run (emit (.attempt .create))) prefixAfter =
        (.ok prefixAfter.frames.length, creationBefore) ∧
      StateT.run (ExceptT.run (admittedCreate input)) creationBefore =
        (creationOutcome, creationAfter) ∧
      frame ∈ creationAfter.frames.drop creationBefore.frames.length ∧
      frame ∈ final.frames ∧ frame.number = receipt.frame ∧
      frame.effect = .created receipt.creator receipt.group receipt.file receipt.directory receipt.mode ∧
      AdmittedCreationCommit input creationBefore creationAfter creationOutcome frame
        receipt.creator receipt.group receipt.file receipt.directory receipt.mode := by
  obtain ⟨frame, member, number, created⟩ := receipt_has_original_frame final receipt present
  have actual := run.actual.trans actualResult
  rw [canonical_evaluation_uses_only_the_closed_mode_dispatch] at actual
  cases knownStore : run.request.store with
  | none => simp only [evaluateUsing, knownStore] at actual; cases actual
  | some store =>
    cases knownEnvironment : run.request.environment with
    | none => simp only [evaluateUsing, knownStore, knownEnvironment] at actual; cases actual
    | some environment =>
      cases knownActor : run.request.actor with
      | none => simp only [evaluateUsing, knownStore, knownEnvironment, knownActor] at actual; cases actual
      | some actor =>
        let started := initial store environment actor run.request.creator run.request.observer
        simp only [evaluateUsing, knownStore, knownEnvironment, knownActor] at actual
        cases execution : StateT.run (ExceptT.run
            (programUsing (canonicalCommand .requireIntendedTemporaryAuthority) run.request.commands)) started with
        | mk outcome terminal =>
          rw [execution] at actual
          have retained : frame ∈ terminal.frames := by
            cases outcome with
            | ok value =>
              cases value
              have same : terminal = final := (Result.ran.inj actual).1
              rw [same]
              exact member
            | error reason =>
              have same : finish terminal reason = final := (Result.ran.inj actual).1
              rw [← same] at member
              exact created_member_before_finish terminal reason frame member receipt.creator receipt.group
                receipt.file receipt.directory receipt.mode created
          rcases program_created_frame_has_original_occurrence run.request.commands started terminal outcome execution
            frame retained receipt.creator receipt.group receipt.file receipt.directory receipt.mode created with old | origin
          · change frame ∈ ([] : List Frame) at old
            exact False.elim (List.not_mem_nil old)
          · rcases origin with ⟨«prefix», input, suffix, prefixAfter, creationBefore, creationAfter,
              creationOutcome, split, prefixRun, attemptRun, creationRun, recent, commit⟩
            exact ⟨store, environment, actor, «prefix», input, suffix, prefixAfter,
              creationBefore, creationAfter, creationOutcome, frame, rfl,
              rfl, rfl, split, prefixRun, attemptRun, creationRun,
              recent, member, number, created, commit⟩

end CWE.TemporaryFileExecution
