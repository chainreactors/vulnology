import Vulnology.CWE.TemporaryPermissionsCreationGuardProperties
import Vulnology.CWE.TemporaryPermissionsProbeProperties
import Vulnology.CWE.FileStoreResolutionStability
import Vulnology.CWE.TemporaryPermissionsCreationCommitContract

/-! Exact original admitted-creation commits. This proof-only component cuts
the existing source action; it defines no preparation or commit evaluator.
Every final outcome is retained, including failures in the original probes. -/
namespace CWE.TemporaryFileExecution

open TemporaryPermissions

private theorem original_helper_and_resolutions_identify_creation_payload
    (input : Creation) (before : State) (prepared : CreationContext)
    (next : FileInformationRuntime.Store) (committed : State)
    (file directory : Resource)
    (checked : CreationPreparation before input prepared)
    (routes : committed.environment.routes = before.environment.routes)
    (version : committed.version = before.version + 1)
    (store : committed.files.store = next)
    (helper : FileStoreOperations.createFile before.environment.routes
      [(prepared.directory.path, prepared.parentWrite.granted)] before.files.store
      input.directory input.name input.id (.data input.values) = .ok next)
    (fileFound : TemporaryPermissionsRuntime.resolveResource committed.environment
      committed.version committed.files.store (prepared.directory.path ++ [input.name]) = .ok file)
    (directoryFound : TemporaryPermissionsRuntime.resolveResource committed.environment
      committed.version committed.files.store prepared.directory.path = .ok directory)
    (consistent : (file.node.id != input.id ||
      file.node.parent != some directory.node.id) = false) :
    ∃ extension : FileInformationRuntime.FreshNodeAppend before.files.store next,
      extension.node = ⟨input.id, some prepared.directory.node.id, input.name, .data input.values⟩ ∧
      file = ⟨before.version + 1, next, prepared.directory.path ++ [input.name], extension.node⟩ ∧
      directory = ⟨before.version + 1, next, prepared.directory.path, prepared.directory.node⟩ := by
  obtain ⟨parent, parentFound, _, _, _, extension, node, childFound⟩ :=
    FileStoreOperations.successful_creation_has_checked_fresh_append
      before.environment.routes [(prepared.directory.path, prepared.parentWrite.granted)]
      before.files.store next input.directory input.name input.id (.data input.values) helper
  have parentResource : prepared.directory =
      (⟨before.version, before.files.store, parent.canonical, parent.node⟩ : Resource) := by
    have original : TemporaryPermissionsRuntime.resolveResource before.environment before.version
        before.files.store input.directory =
          .ok (⟨before.version, before.files.store, parent.canonical, parent.node⟩ : Resource) := by
      simp only [TemporaryPermissionsRuntime.resolveResource, TemporaryPermissionsRuntime.fromFile,
        parentFound, Except.mapError, bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (checked.parent.symm.trans original)
  have canonical : prepared.directory.path = parent.canonical :=
    congrArg (fun resource : Resource => resource.path) parentResource
  have parentNode : prepared.directory.node = parent.node :=
    congrArg (fun resource : Resource => resource.node) parentResource
  have exactFile : file =
      (⟨before.version + 1, next, prepared.directory.path ++ [input.name], extension.node⟩ : Resource) := by
    have original : TemporaryPermissionsRuntime.resolveResource committed.environment
        committed.version committed.files.store (prepared.directory.path ++ [input.name]) =
          .ok (⟨before.version + 1, next,
            prepared.directory.path ++ [input.name], extension.node⟩ : Resource) := by
      simp only [TemporaryPermissionsRuntime.resolveResource, TemporaryPermissionsRuntime.fromFile,
        routes, version, store, canonical, childFound, Except.mapError,
        bind, Except.bind, pure, Except.pure]
    exact Except.ok.inj (fileFound.symm.trans original)
  have appendedNode : extension.node =
      (⟨input.id, some prepared.directory.node.id, input.name, .data input.values⟩ :
        FileInformationRuntime.Node) := by
    simpa only [parentNode] using node
  have directoryId : parent.node.id = directory.node.id := by
    have original : file.node.parent = some directory.node.id :=
      bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp consistent).2
    simpa only [exactFile, node, Option.some.injEq] using original
  cases resolvedDirectory : FileInformationRuntime.resolveWithRoutes
      before.environment.routes next prepared.directory.path with
  | error reason =>
      simp only [TemporaryPermissionsRuntime.resolveResource, TemporaryPermissionsRuntime.fromFile,
        routes, store, resolvedDirectory, Except.mapError, bind, Except.bind] at directoryFound
      cases directoryFound
  | ok obtained =>
      have exactDirectory : directory =
          (⟨committed.version, next, obtained.canonical, obtained.node⟩ : Resource) := by
        have original : TemporaryPermissionsRuntime.resolveResource committed.environment
            committed.version committed.files.store prepared.directory.path =
              .ok (⟨committed.version, next, obtained.canonical, obtained.node⟩ : Resource) := by
          simp only [TemporaryPermissionsRuntime.resolveResource, TemporaryPermissionsRuntime.fromFile,
            routes, store, resolvedDirectory, Except.mapError, bind, Except.bind, pure, Except.pure]
        exact Except.ok.inj (directoryFound.symm.trans original)
      have parentAfter := FileInformationRuntime.fresh_append_preserves_complete_successful_resolution
        before.environment.routes before.files.store next extension input.directory parent parentFound
      have originalParent := FileInformationRuntime.successful_resolution_retains_checked_target
        before.environment.routes next input.directory parent parentAfter
      have originalDirectory := FileInformationRuntime.successful_resolution_retains_checked_target
        before.environment.routes next prepared.directory.path obtained resolvedDirectory
      have sameId : parent.node.id = obtained.node.id := by
        simpa only [exactDirectory] using directoryId
      rw [← sameId] at originalDirectory
      have sameNode : parent.node = obtained.node :=
        Except.ok.inj (originalParent.symm.trans originalDirectory)
      have samePath := FileInformationRuntime.successful_resolutions_of_same_node_have_one_canonical_path
        before.environment.routes next input.directory prepared.directory.path parent obtained
        parentAfter resolvedDirectory sameNode
      refine ⟨extension, appendedNode, exactFile, ?_⟩
      rw [exactDirectory, version, ← samePath, ← sameNode, ← canonical, ← parentNode]

private theorem original_plan_prefix_contains_no_new_creation
    (before guardAfter after : State) (frame : Frame)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode)
    (plans : ProspectiveExtension before guardAfter)
    (recent : frame ∈ after.frames.drop before.frames.length)
    (created : frame.effect = .created creator group file directory mode)
    (sameFrames : after.frames = guardAfter.frames) : False := by
  obtain ⟨_, _, suffix, appended, planned⟩ := plans
  have member : frame ∈ suffix := by
    simpa only [sameFrames, appended, List.drop_append_eq_append_drop,
      List.drop_length, List.nil_append, Nat.sub_self, Nat.zero_sub, List.drop_zero] using recent
  obtain ⟨observation, effect⟩ := planned frame member
  exact (prospective_record_is_not_an_actual_creation observation creator group file directory mode)
    (effect.symm.trans created)

private theorem the_only_new_creation_is_the_original_emitted_frame
    (before guardAfter emittedAfter after : State) (emitted frame : Frame)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode)
    (plans : ProspectiveExtension before guardAfter)
    (emittedFrames : emittedAfter.frames = guardAfter.frames ++ [emitted])
    (probes : FrameExtension NoCreatedFrame emittedAfter after)
    (recent : frame ∈ after.frames.drop before.frames.length)
    (created : frame.effect = .created creator group file directory mode) : frame = emitted := by
  obtain ⟨_, _, plannedSuffix, guardFrames, planned⟩ := plans
  obtain ⟨probeSuffix, afterFrames, noncreation⟩ := probes
  have member : frame ∈ plannedSuffix ++ emitted :: probeSuffix := by
    simpa only [afterFrames, emittedFrames, guardFrames, List.append_assoc,
      List.singleton_append, List.drop_append_eq_append_drop, List.drop_length,
      List.nil_append, Nat.sub_self, Nat.zero_sub, List.drop_zero] using recent
  rcases List.mem_append.mp member with inPlans | inRest
  · obtain ⟨observation, effect⟩ := planned frame inPlans
    exact False.elim ((prospective_record_is_not_an_actual_creation observation
      creator group file directory mode) (effect.symm.trans created))
  · rcases List.mem_cons.mp inRest with same | inProbes
    · exact same
    · exact False.elim (noncreation frame inProbes creator group file directory mode created)

/-- Every newly recorded creation is the original successful helper/commit and
the unique original emit. Its packet, successful guard and shared continuation
are those of this exact run. Later probe failures retain their original states. -/
theorem new_created_frame_is_the_exact_original_admitted_commit
    (input : Creation) (before after : State) (outcome : Except Failure Unit)
    (actual : StateT.run (ExceptT.run (admittedCreate input)) before = (outcome, after))
    (frame : Frame) (recent : frame ∈ after.frames.drop before.frames.length)
    (creator group : Nat) (file directory : Resource) (mode : CreationMode)
    (created : frame.effect = .created creator group file directory mode) :
    AdmittedCreationCommit input before after outcome frame creator group file directory mode := by
  obtain ⟨prepared, guardAfter, continuation, checked, factor, guardRun, continued⟩ :=
    new_created_frame_requires_the_original_successful_admission
      input before after outcome actual frame recent creator group file directory mode created
  have plans := admission_preserves_all_original_execution_data_and_appends_only_prospective_records
    input prepared before
  rw [guardRun] at plans
  have sameEnvironment : guardAfter.environment = before.environment :=
    congrArg Snapshot.environment plans.1
  have sameVersion : guardAfter.version = before.version := congrArg Snapshot.version plans.1
  obtain ⟨ancestors, ancestorsFound⟩ := checked.ancestors
  obtain ⟨search, searchFound, searchGranted⟩ := checked.search
  change StateT.run (ExceptT.run (createWithAdmission admitCreation input)) before =
    (outcome, after) at actual
  conv at actual =>
    lhs
    change StateT.run (ExceptT.run ((get : Action State) >>= _)) before
    rw [ExceptState.run_bind, ExceptState.run_get]
    dsimp only
    rw [ExceptState.run_bind, ExceptState.run_lift, checked.creator]
    dsimp only
    rw [ExceptState.run_bind, atPath, ExceptState.run_bind, ExceptState.run_get]
    dsimp only
    rw [checkedScope, ExceptState.run_lift, checked.parent]
    rw [Except.mapError]
    dsimp only
    rw [checked.directory]
    simp only [Bool.false_eq_true, if_false]
    rw [ExceptState.run_bind, ExceptState.run_pure]
    dsimp only
    rw [ExceptState.run_bind, ExceptState.run_lift, checked.scheme]
    dsimp only
    rw [ExceptState.run_bind, ExceptState.run_lift, checked.mode]
    dsimp only
    rw [ExceptState.run_bind, ExceptState.run_lift, checked.group]
    dsimp only
    rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift, ancestorsFound]
    rw [Except.mapError]
    dsimp only
    rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift, searchFound]
    rw [Except.mapError]
    dsimp only
    rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift, searchGranted]
    rw [Except.mapError]
    dsimp only
    rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift, checked.write]
    rw [Except.mapError]
    dsimp only
    rw [ExceptState.run_bind, checkedScope, ExceptState.run_lift, checked.writeGranted]
    rw [Except.mapError]
    dsimp only
    rw [checked.freshControl]
    simp only [Bool.false_eq_true, if_false]
    rw [ExceptState.run_bind, ExceptState.run_pure]
    dsimp only
    change StateT.run (ExceptT.run (admitCreation input prepared >>= _)) before
    rw [ExceptState.run_bind, guardRun]
    dsimp only
  cases helper : FileStoreOperations.createFile before.environment.routes
      [(prepared.directory.path, prepared.parentWrite.granted)] before.files.store
      input.directory input.name input.id (.data input.values) with
  | error reason =>
      conv at actual =>
        lhs
        rw [ExceptState.run_bind, stored, ExceptState.run_lift, helper]
        rw [Except.mapError]
        dsimp only
      have sameFrames : after.frames = guardAfter.frames :=
        (congrArg (fun result => result.2.frames) actual).symm
      exact False.elim (original_plan_prefix_contains_no_new_creation before guardAfter after frame
        creator group file directory mode plans recent created sameFrames)
  | ok next =>
      conv at actual =>
        lhs
        rw [ExceptState.run_bind, stored, ExceptState.run_lift, helper]
        rw [Except.mapError]
        dsimp only
      let control : TemporaryPermissionsRuntime.NodeControl :=
        ⟨some prepared.scheme, some prepared.mode.effective, some prepared.creator, some prepared.group⟩
      let committed : State := {guardAfter with
        files := {guardAfter.files with store := next}
        environment := {guardAfter.environment with
          controls := guardAfter.environment.controls ++ [(input.id, control)]}
        version := guardAfter.version + 1}
      have committedRun : StateT.run (ExceptT.run (modify fun current : State => {current with
          files := {current.files with store := next}
          environment := {current.environment with
            controls := current.environment.controls ++ [(input.id, control)]}
          version := current.version + 1} : Action Unit)) guardAfter = (.ok (), committed) := by
        rfl
      conv at actual =>
        lhs
        rw [ExceptState.run_bind, committedRun]
        dsimp only
        rw [ExceptState.run_bind, atPath, ExceptState.run_bind, ExceptState.run_get]
        dsimp only
        rw [checkedScope, ExceptState.run_lift]
      cases fileFound : TemporaryPermissionsRuntime.resolveResource committed.environment
          committed.version committed.files.store (prepared.directory.path ++ [input.name]) with
      | error reason =>
          conv at actual =>
            lhs
            rw [fileFound, Except.mapError]
            dsimp only
          have sameFrames : after.frames = guardAfter.frames :=
            (congrArg (fun result => result.2.frames) actual).symm
          exact False.elim (original_plan_prefix_contains_no_new_creation before guardAfter after frame
            creator group file directory mode plans recent created sameFrames)
      | ok actualFile =>
          have filePathRun : StateT.run (ExceptT.run
              (atPath (prepared.directory.path ++ [input.name]))) committed = (.ok actualFile, committed) := by
            change StateT.run (ExceptT.run ((get : Action State) >>= _)) committed = (.ok actualFile, committed)
            rw [ExceptState.run_bind, ExceptState.run_get]
            dsimp only
            rw [checkedScope, ExceptState.run_lift, fileFound]
            rw [Except.mapError]
          conv at actual =>
            lhs
            rw [fileFound, Except.mapError]
            dsimp only
            rw [ExceptState.run_bind, atPath, ExceptState.run_bind, ExceptState.run_get]
            dsimp only
            rw [checkedScope, ExceptState.run_lift]
          cases directoryFound : TemporaryPermissionsRuntime.resolveResource committed.environment
              committed.version committed.files.store prepared.directory.path with
          | error reason =>
              conv at actual =>
                lhs
                rw [directoryFound, Except.mapError]
                dsimp only
              have sameFrames : after.frames = guardAfter.frames :=
                (congrArg (fun result => result.2.frames) actual).symm
              exact False.elim (original_plan_prefix_contains_no_new_creation before guardAfter after frame
                creator group file directory mode plans recent created sameFrames)
          | ok actualDirectory =>
              have directoryPathRun : StateT.run (ExceptT.run (atPath prepared.directory.path)) committed =
                  (.ok actualDirectory, committed) := by
                change StateT.run (ExceptT.run ((get : Action State) >>= _)) committed =
                  (.ok actualDirectory, committed)
                rw [ExceptState.run_bind, ExceptState.run_get]
                dsimp only
                rw [checkedScope, ExceptState.run_lift, directoryFound]
                rw [Except.mapError]
              conv at actual =>
                lhs
                rw [directoryFound, Except.mapError]
                dsimp only
              cases consistent : actualFile.node.id != input.id ||
                  actualFile.node.parent != some actualDirectory.node.id with
              | true =>
                  conv at actual =>
                    lhs
                    rw [consistent]
                    simp only [if_true]
                    rw [ExceptState.run_bind, ExceptState.run_throw]
                    dsimp only
                  have sameFrames : after.frames = guardAfter.frames :=
                    (congrArg (fun result => result.2.frames) actual).symm
                  exact False.elim (original_plan_prefix_contains_no_new_creation before guardAfter after frame
                    creator group file directory mode plans recent created sameFrames)
              | false =>
                  conv at actual =>
                    lhs
                    rw [consistent]
                    simp only [Bool.false_eq_true, if_false]
                    rw [ExceptState.run_bind, ExceptState.run_pure]
                    dsimp only
                  let emitted : Frame := ⟨committed.frames.length, committed.commandIndex,
                    committed.snapshot, .created prepared.creator prepared.group actualFile actualDirectory prepared.mode⟩
                  let emittedState : State := {committed with frames := committed.frames ++ [emitted]}
                  have emittedRun : StateT.run (ExceptT.run (emit
                      (.created prepared.creator prepared.group actualFile actualDirectory prepared.mode))) committed =
                        (.ok emitted.number, emittedState) :=
                    recording_an_effect_retains_all_earlier_frames_and_the_original_snapshot committed
                      (.created prepared.creator prepared.group actualFile actualDirectory prepared.mode)
                  conv at actual =>
                    lhs
                    rw [ExceptState.run_bind, emittedRun]
                    dsimp only
                  have probeCuts : ∃ (discoveryOutcome : Except Failure Unit) (discoveryAfter : State),
                      StateT.run (ExceptT.run (probeDiscovery actualDirectory)) emittedState =
                        (discoveryOutcome, discoveryAfter) ∧
                      (match discoveryOutcome with
                       | .error reason => outcome = .error reason ∧ after = discoveryAfter
                       | .ok () => StateT.run (ExceptT.run (probeRead actualFile)) discoveryAfter = (outcome, after)) ∧
                      FrameExtension NoCreatedFrame emittedState after := by
                    cases discoveryRun : StateT.run (ExceptT.run (probeDiscovery actualDirectory)) emittedState with
                    | mk discoveryOutcome discoveryAfter =>
                        have discoveryFrames := probe_discovery_only_appends_noncreation_frames actualDirectory emittedState
                        rw [discoveryRun] at discoveryFrames
                        cases discoveryOutcome with
                        | error reason =>
                            rw [ExceptState.run_bind, discoveryRun] at actual
                            have result : .error reason = outcome := congrArg Prod.fst actual
                            have finalState : discoveryAfter = after := congrArg Prod.snd actual
                            exact ⟨.error reason, discoveryAfter, rfl,
                              ⟨result.symm, finalState.symm⟩, finalState ▸ discoveryFrames⟩
                        | ok value =>
                            cases value
                            rw [ExceptState.run_bind, discoveryRun] at actual
                            change StateT.run (ExceptT.run (probeRead actualFile)) discoveryAfter =
                              (outcome, after) at actual
                            have readFrames := probe_read_only_appends_noncreation_frames actualFile discoveryAfter
                            rw [actual] at readFrames
                            exact ⟨.ok (), discoveryAfter, rfl, actual,
                              discoveryFrames.trans readFrames⟩
                  obtain ⟨discoveryOutcome, discoveryAfter, discoveryRun, discoveryResult, probeFrames⟩ := probeCuts
                  have onlyOriginal : frame = emitted :=
                    the_only_new_creation_is_the_original_emitted_frame before guardAfter emittedState after emitted frame
                      creator group file directory mode plans rfl probeFrames recent created
                  have payload : Effect.created creator group file directory mode =
                      .created prepared.creator prepared.group actualFile actualDirectory prepared.mode :=
                    created.symm.trans (congrArg Frame.effect onlyOriginal)
                  injection payload with creatorSame groupSame fileSame directorySame modeSame
                  have routes : committed.environment.routes = before.environment.routes := by
                    change guardAfter.environment.routes = before.environment.routes
                    exact congrArg TemporaryPermissionsRuntime.Environment.routes sameEnvironment
                  have version : committed.version = before.version + 1 := by
                    exact congrArg (fun value => value + 1) sameVersion
                  obtain ⟨extension, exactNode, exactFile, exactDirectory⟩ :=
                    original_helper_and_resolutions_identify_creation_payload input before prepared next committed
                      actualFile actualDirectory checked routes version rfl helper fileFound directoryFound consistent
                  refine ⟨prepared, guardAfter, continuation, checked, factor, guardRun, continued, plans,
                    next, helper, extension, exactNode, creatorSame, groupSame, modeSame,
                    fileSame.trans exactFile, directorySame.trans exactDirectory, ?_, ?_, ?_, ?_, ?_,
                    discoveryOutcome, discoveryAfter, ?_, ?_⟩
                  · simpa only [emitted, creatorSame, groupSame, fileSame, directorySame, modeSame] using onlyOriginal
                  · simpa only [fileSame] using filePathRun
                  · simpa only [directorySame] using directoryPathRun
                  · simpa only [emittedState, ← onlyOriginal,
                      creatorSame, groupSame, fileSame, directorySame, modeSame] using emittedRun
                  · simpa only [emittedState, ← onlyOriginal] using probeFrames
                  · simpa only [emittedState, ← onlyOriginal, directorySame] using discoveryRun
                  · cases discoveryOutcome with
                    | error reason => exact discoveryResult
                    | ok value =>
                        cases value
                        simpa only [fileSame] using discoveryResult

end CWE.TemporaryFileExecution
