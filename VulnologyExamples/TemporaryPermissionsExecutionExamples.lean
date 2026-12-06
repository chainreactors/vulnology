import Vulnology.CWE.TemporaryPermissionsSourceInterpretation
import Vulnology.CWE.TemporaryPermissionsExecutionAudit

/-! End-to-end actual temporary creation, original handles, scoped reads/lists,
probe/source attribution, partial failures and the exact stopped suffix. -/
namespace CWE.TemporaryFileExecution.Examples

open TemporaryPermissions

private def fullRights : Rights := ⟨true, true, true⟩
private def readWriteRights : Rights := ⟨true, true, false⟩
private def readRights : Rights := ⟨true, false, false⟩
private def readSearchRights : Rights := ⟨true, false, true⟩
private def writeMask : Rights := ⟨false, true, false⟩
private def noRights : Rights := ⟨false, false, false⟩
private def mode0666 : Mode := ⟨readWriteRights, readWriteRights, readWriteRights⟩
private def mode0600 : Mode := ⟨readWriteRights, noRights, noRights⟩
private def mode0000 : Mode := ⟨noRights, noRights, noRights⟩
private def mask0022 : Mode := ⟨noRights, writeMask, writeMask⟩
private def rootNode : FileInformationRuntime.Node := ⟨0, none, 0, .directory⟩
private def directoryNode : FileInformationRuntime.Node := ⟨1, some 0, 10, .directory⟩
private def initialStore : FileInformationRuntime.Store := [rootNode, directoryNode]
private def control (other : Rights) : TemporaryPermissionsRuntime.NodeControl :=
  ⟨some .modeBits, some ⟨fullRights, other, other⟩, some 0, some 0⟩
private def environment (directoryRights : Rights) : Environment :=
  { routes := [([], .direct), ([10], .direct), ([10, 20], .direct)]
    controls := [(0, control fullRights), (1, control directoryRights)]
    memberships := [((1, 0), false)]
    fileIntent := [((1, 2, .read), false), ((1, 2, .write), false)]
    exposureIntent := [((1, 2, .existence), false), ((1, 2, .access .read), false),
      ((0, 2, .existence), true), ((0, 2, .access .read), true)] }
private def creation (mode : Mode) (mask : Mode) : Creation :=
  { directory := [10]
    name := 20
    id := 2
    values := [99]
    group := some 0
    scheme := some .modeBits
    requested := some (.explicit mode)
    apiDefault := none
    umask := some mask }
private def sourceCommands (input : Creation) : List Command :=
  [.create input, .open [10, 20] 5 .fileRead, .read 5,
    .open [10] 6 .directoryList, .list 6]
private def request (policy : Environment) (commands : List Command) : Request :=
  { occurrence := 18
    store := some initialStore
    environment := some policy
    actor := some 0
    creator := some 0
    observer := some 1
    commands }
private def publicParent : Request := request (environment readSearchRights)
  (sourceCommands (creation mode0666 mask0022))
private def privateParent : Request := request (environment noRights)
  (sourceCommands (creation mode0666 mask0022))
private def privateFile : Request := request (environment readSearchRights)
  (sourceCommands (creation mode0600 mask0022))

private def configured (result : Result) : List (Nat × ModeAction × Bool × Bool) :=
  result.frames.filterMap fun frame => match frame.effect with
    | .configured decision => some (decision.permission.actor, decision.permission.action,
        decision.permission.granted, decision.intended)
    | _ => none
private def exposures (result : Result) : List (Nat × TemporaryFileExposure ModeAction × Bool) :=
  result.frames.filterMap fun frame => match frame.effect with
    | .exposed decision => some (decision.actor, decision.exposure, decision.intended)
    | _ => none
private def reads (result : Result) : List (OperationOrigin × Nat × List Nat) :=
  result.frames.filterMap fun frame => match frame.effect with
    | .read origin observation => some (origin, observation.permission.actor, observation.artifact.values)
    | _ => none
private def listings (result : Result) : List (OperationOrigin × Nat × List Nat) :=
  result.frames.filterMap fun frame => match frame.effect with
    | .listed origin observation => some (origin, observation.permission.actor, observation.artifact.values)
    | _ => none
private def blocked (result : Result) : List (Probe × TemporaryPermissionsRuntime.Failure) :=
  result.frames.filterMap fun frame => match frame.effect with
    | .blocked probe reason => some (probe, reason)
    | _ => none
private def attempts (result : Result) : List CommandKind :=
  result.frames.filterMap fun frame => match frame.effect with
    | .attempt kind => some kind
    | _ => none

theorem actual_create_open_read_and_list_all_complete :
    (summarize (evaluate publicParent)).outcome = .done := by
  decide +kernel

theorem actual_create_uses_the_real_store_and_keeps_actual_handle_numbers :
    (evaluate publicParent).committedState.map (fun state =>
      (state.files.store, state.files.handles.map FileInformationRuntime.Handle.number)) =
      some (initialStore ++ [⟨2, some 1, 20, .data [99]⟩], [5, 6]) := by
  decide +kernel

theorem actual_probe_reads_and_source_reads_keep_their_distinct_real_actors :
    reads (evaluate publicParent) =
      [(.creationProbe .fileRead, 1, [99]), (.source, 0, [99])] := by
  decide +kernel

theorem actual_probe_listings_and_source_listings_keep_the_real_filename :
    listings (evaluate publicParent) =
      [(.creationProbe .parentDiscovery, 1, [20]), (.source, 0, [20])] := by
  decide +kernel

theorem actual_owner_open_records_the_observer_configured_grant :
    configured (evaluate privateParent) = [(1, .read, true, false)] := by
  decide +kernel

theorem private_ancestor_blocks_observer_probes_without_blocking_owner_acquisition :
    (summarize (evaluate privateParent)).outcome = .done ∧
      blocked (evaluate privateParent) =
        [(.parentDiscovery, .denied 1 1 .read), (.fileRead, .denied 1 1 .searchOrExecute)] ∧
      reads (evaluate privateParent) = [(.source, 0, [99])] := by
  decide +kernel

theorem private_file_in_listable_directory_has_only_observer_name_exposure :
    configured (evaluate privateFile) = [] ∧
      exposures (evaluate privateFile) =
        [(1, .existence, false), (0, .access .read, true), (0, .existence, true)] ∧
      reads (evaluate privateFile) = [(.source, 0, [99])] := by
  decide +kernel

private def zeroMode : Request := request (environment noRights)
  (sourceCommands (creation mode0000 mode0000))

theorem zero_mode_keeps_the_created_file_before_the_real_owner_open_denial :
    (summarize (evaluate zeroMode)).outcome = .error (.scoped (.denied 0 2 .read)) ∧
      (evaluate zeroMode).committedState.map (fun state =>
        (state.files.store, state.files.handles)) =
          some (initialStore ++ [⟨2, some 1, 20, .data [99]⟩], []) ∧
      attempts (evaluate zeroMode) = [.create, .open] := by
  decide +kernel

private def staleControl : Request := request
  {(environment noRights) with controls :=
    [(0, control fullRights), (1, control noRights), (2, control noRights)]}
  (sourceCommands (creation mode0666 mask0022))

theorem control_freshness_failure_precedes_helper_and_has_no_creation_effect :
    (summarize (evaluate staleControl)).effects =
      [.attempt .create, .failed (.preexistingControl 2)] ∧
      (evaluate staleControl).committedState.map (fun state => state.files.store) =
        some initialStore := by
  decide +kernel

theorem unknown_observer_does_not_default_to_the_owner_after_actual_creation :
    (summarize (evaluate {privateParent with observer := none})).outcome = .error .unknownObserver ∧
      (evaluate {privateParent with observer := none}).committedState.map
        (fun state => state.files.store) =
          some (initialStore ++ [⟨2, some 1, 20, .data [99]⟩]) := by
  decide +kernel

private def unknownReadIntent : Request := request
  {(environment noRights) with fileIntent := []}
  (sourceCommands (creation mode0666 mask0022))

theorem unknown_grant_intent_keeps_the_already_opened_original_handle :
    (summarize (evaluate unknownReadIntent)).outcome =
      .error (.scoped (.unknownFileIntent 1 2 .read)) ∧
      (evaluate unknownReadIntent).committedState.map
        (fun state => state.files.handles.map FileInformationRuntime.Handle.number) = some [5] ∧
      attempts (evaluate unknownReadIntent) = [.create, .open] := by
  decide +kernel

private def unknownExposure : Request := request
  {(environment readSearchRights) with exposureIntent := []}
  (sourceCommands (creation mode0666 mask0022))

theorem unknown_exposure_keeps_the_real_probe_listing_and_stops_the_suffix :
    (summarize (evaluate unknownExposure)).outcome =
      .error (.scoped (.unknownExposureIntent 1 2 .existence)) ∧
      listings (evaluate unknownExposure) = [(.creationProbe .parentDiscovery, 1, [20])] ∧
      attempts (evaluate unknownExposure) = [.create] := by
  decide +kernel

private def partialIntent : Request := request
  {(environment noRights) with fileIntent := [((1, 2, .read), false)]}
  (sourceCommands (creation mode0666 mode0000))

theorem earlier_known_unintended_grant_survives_the_later_first_fatal_error :
    configured (evaluate partialIntent) = [(1, .read, true, false)] ∧
      (summarize (evaluate partialIntent)).outcome =
        .error (.scoped (.unknownFileIntent 1 2 .write)) ∧
      attempts (evaluate partialIntent) = [.create, .open] := by
  decide +kernel

theorem reopening_the_real_created_file_does_not_reapply_creation_metadata :
    (summarize (evaluate (request (environment noRights)
      [.create (creation mode0666 mask0022), .open [10, 20] 5 .fileRead,
        .open [10, 20] 7 .fileRead]))).outcome = .done := by
  decide +kernel

theorem original_handle_uniqueness_failure_is_retained :
    (summarize (evaluate (request (environment noRights)
      [.create (creation mode0666 mask0022), .open [10, 20] 5 .fileRead,
        .open [10, 20] 5 .fileRead]))).outcome =
      .error (.scoped (.file .ambiguousHandle)) := by
  decide +kernel

theorem missing_original_handle_is_checked_before_open_provenance :
    (summarize (evaluate (request (environment noRights) [.read 55]))).outcome =
      .error (.scoped (.file .unknownHandle)) := by
  decide +kernel

theorem initial_ordinary_file_is_not_relabeled_temporary :
    (summarize (evaluate
      {(request (environment noRights) [.open [10, 20] 5 .fileRead]) with
        store := some (initialStore ++ [⟨2, some 1, 20, .data [99]⟩])})).outcome =
      .error (.unknownCreationProvenance 2) := by
  decide +kernel

theorem initial_unknown_environment_retains_the_complete_original_request :
    evaluate {privateParent with environment := none} =
      .rejected {privateParent with environment := none} .unknownEnvironment := by
  decide +kernel


/- The following values construct real public witnesses. Their actual-frame
membership and original lower calls are proved against the complete evaluator. -/
private def mode0644 : Mode := ⟨readWriteRights, readRights, readRights⟩
private def createdNode : FileInformationRuntime.Node := ⟨2, some 1, 20, .data [99]⟩
private def createdStore : FileInformationRuntime.Store := initialStore ++ [createdNode]
private def actualFile : Resource := ⟨1, createdStore, [10, 20], createdNode⟩
private def actualDirectory : Resource := ⟨1, createdStore, [10], directoryNode⟩
private def actualRoot : Resource := ⟨1, createdStore, [], rootNode⟩
private def actualMode : CreationMode := ⟨.explicit, mode0666, mask0022, mode0644⟩
private def fileReadPermission (actor : Nat) : TemporaryPermissionsRuntime.PermissionObservation :=
  ⟨actor, 2, 0, if actor = 0 then .owner else .other, mode0644, .read, true⟩
private def directoryPermission (actor node : Nat) (rights : Rights) (action : ModeAction) :
    TemporaryPermissionsRuntime.PermissionObservation :=
  ⟨actor, node, 0, if actor = 0 then .owner else .other,
    ⟨fullRights, rights, rights⟩, action, true⟩
private def readObservation (actor : Nat) : TemporaryPermissionsRuntime.ReadObservation :=
  ⟨actualFile,
    [⟨actualRoot, directoryPermission actor 0 fullRights .searchOrExecute⟩,
     ⟨actualDirectory, directoryPermission actor 1 readSearchRights .searchOrExecute⟩],
    fileReadPermission actor, ⟨[10, 20], .data [99], [99]⟩⟩
private def listingObservation : TemporaryPermissionsRuntime.ListingObservation :=
  ⟨actualDirectory,
    [⟨actualRoot, directoryPermission 1 0 fullRights .searchOrExecute⟩],
    directoryPermission 1 1 readSearchRights .read, ⟨[10], .directory, [20]⟩⟩
private def privateRun : ActualRun := ActualRun.ofRequest privateParent
private def publicRun : ActualRun := ActualRun.ofRequest publicParent

private theorem exactlyOk (result : Except Error Value) (expected : Value)
    (checked : result.toOption = some expected) :
    result = .ok expected := by
  cases result with
  | ok value => exact congrArg Except.ok (Option.some.inj checked)
  | error reason => cases checked

private theorem actualParent : FileAccessRuntime.directlyInside actualDirectory actualFile := by
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  simp [actualFile, actualDirectory, createdStore]

private def actualPrivateCreation : CreationEvidence privateRun where
  located := privateRun.frameAt ⟨1, by decide +kernel⟩
  creator := 0
  group := 0
  file := actualFile
  directory := actualDirectory
  mode := actualMode
  created := by decide +kernel
  fileSnapshot := ⟨by decide +kernel, by decide +kernel⟩
  directorySnapshot := ⟨by decide +kernel, by decide +kernel⟩
  parent := actualParent

private def actualPublicCreation : CreationEvidence publicRun where
  located := publicRun.frameAt ⟨1, by decide +kernel⟩
  creator := 0
  group := 0
  file := actualFile
  directory := actualDirectory
  mode := actualMode
  created := by decide +kernel
  fileSnapshot := ⟨by decide +kernel, by decide +kernel⟩
  directorySnapshot := ⟨by decide +kernel, by decide +kernel⟩
  parent := actualParent

private def actualPrivateAcquisition : AcquisitionEvent privateRun where
  located := privateRun.frameAt ⟨6, by decide +kernel⟩
  decision := ⟨actualFile, 1, 5, fileReadPermission 1, false⟩
  configured := by decide +kernel
  creation := actualPrivateCreation
  acquisition := privateRun.frameAt ⟨5, by decide +kernel⟩
  handle := ⟨5, [10, 20], 2⟩
  intent := .fileRead
  opened := by decide +kernel
  fileIntent := by decide +kernel
  creationReference := by decide +kernel
  acquisitionReference := by decide +kernel
  creationBefore := by decide +kernel
  acquisitionBefore := by decide +kernel
  sameTemporaryNode := by decide +kernel
  resourceSnapshot := ⟨by decide +kernel, by decide +kernel⟩
  acquiredSnapshot := ⟨by decide +kernel, by decide +kernel⟩
  originalHandle := by decide +kernel
  originalOpen := by decide +kernel
  sameEnvironment := by decide +kernel
  observer := by decide +kernel
  permission := by exact exactlyOk _ _ (by decide +kernel)
  knownIntent := by exact exactlyOk _ _ (by decide +kernel)
  relevant := by decide +kernel
  granted := by decide +kernel

private def actualPublicAcquisition : AcquisitionEvent publicRun where
  located := publicRun.frameAt ⟨8, by decide +kernel⟩
  decision := ⟨actualFile, 1, 7, fileReadPermission 1, false⟩
  configured := by decide +kernel
  creation := actualPublicCreation
  acquisition := publicRun.frameAt ⟨7, by decide +kernel⟩
  handle := ⟨5, [10, 20], 2⟩
  intent := .fileRead
  opened := by decide +kernel
  fileIntent := by decide +kernel
  creationReference := by decide +kernel
  acquisitionReference := by decide +kernel
  creationBefore := by decide +kernel
  acquisitionBefore := by decide +kernel
  sameTemporaryNode := by decide +kernel
  resourceSnapshot := ⟨by decide +kernel, by decide +kernel⟩
  acquiredSnapshot := ⟨by decide +kernel, by decide +kernel⟩
  originalHandle := by decide +kernel
  originalOpen := by decide +kernel
  sameEnvironment := by decide +kernel
  observer := by decide +kernel
  permission := by exact exactlyOk _ _ (by decide +kernel)
  knownIntent := by exact exactlyOk _ _ (by decide +kernel)
  relevant := by decide +kernel
  granted := by decide +kernel

private def actualProbeListing : ListingEvidence publicRun where
  located := publicRun.frameAt ⟨2, by decide +kernel⟩
  origin := .creationProbe .parentDiscovery
  observation := listingObservation
  listed := by decide +kernel
  snapshot := ⟨by decide +kernel, by decide +kernel⟩
  lower := by exact exactlyOk _ _ (by decide +kernel)
  original := by decide +kernel

private def actualProbeRead : ReadEvidence publicRun where
  located := publicRun.frameAt ⟨4, by decide +kernel⟩
  origin := .creationProbe .fileRead
  observation := readObservation 1
  read := by decide +kernel
  snapshot := ⟨by decide +kernel, by decide +kernel⟩
  lower := by exact exactlyOk _ _ (by decide +kernel)
  original := by decide +kernel

private def actualSourceRead : ReadEvidence publicRun where
  located := publicRun.frameAt ⟨10, by decide +kernel⟩
  origin := .source
  observation := readObservation 0
  read := by decide +kernel
  snapshot := ⟨by decide +kernel, by decide +kernel⟩
  lower := by exact exactlyOk _ _ (by decide +kernel)
  original := by decide +kernel

private def actualDiscovery : ExposureEvent publicRun where
  located := publicRun.frameAt ⟨3, by decide +kernel⟩
  decision := ⟨actualFile, actualDirectory, 1, 2, 1,
    directoryPermission 1 1 readSearchRights .read, .existence, false⟩
  exposed := by decide +kernel
  creation := actualPublicCreation
  creationReference := by decide +kernel
  creationBefore := by decide +kernel
  operationBefore := by decide +kernel
  sameTemporaryNode := by decide +kernel
  sameParent := by decide +kernel
  fileSnapshot := ⟨by decide +kernel, by decide +kernel⟩
  directorySnapshot := ⟨by decide +kernel, by decide +kernel⟩
  parent := actualParent
  permissionActor := by decide +kernel
  permissionNode := by decide +kernel
  granted := by decide +kernel
  permission := by exact exactlyOk _ _ (by decide +kernel)
  knownIntent := by exact exactlyOk _ _ (by decide +kernel)
  enabled := .discovery actualProbeListing (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def actualReadExposure : ExposureEvent publicRun where
  located := publicRun.frameAt ⟨5, by decide +kernel⟩
  decision := ⟨actualFile, actualDirectory, 1, 4, 1,
    directoryPermission 1 1 readSearchRights .searchOrExecute, .access .read, false⟩
  exposed := by decide +kernel
  creation := actualPublicCreation
  creationReference := by decide +kernel
  creationBefore := by decide +kernel
  operationBefore := by decide +kernel
  sameTemporaryNode := by decide +kernel
  sameParent := by decide +kernel
  fileSnapshot := ⟨by decide +kernel, by decide +kernel⟩
  directorySnapshot := ⟨by decide +kernel, by decide +kernel⟩
  parent := actualParent
  permissionActor := by decide +kernel
  permissionNode := by decide +kernel
  granted := by decide +kernel
  permission := by exact exactlyOk _ _ (by decide +kernel)
  knownIntent := by exact exactlyOk _ _ (by decide +kernel)
  enabled := .read actualProbeRead (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨⟨actualDirectory, directoryPermission 1 1 readSearchRights .searchOrExecute⟩,
      by decide +kernel, rfl, rfl⟩

theorem actual_owner_acquisition_with_blocked_observer_is_a_real_cwe378_witness :
    Nonempty (AcquisitionEvent privateRun) ∧
      InsecureTemporaryFilePermissions (acquisitionModel privateRun) actualPrivateAcquisition := by
  exact ⟨⟨actualPrivateAcquisition⟩,
    (acquisition_weakness_exactly_matches_known_unintended_grant _).2 rfl⟩

private def onlyReader (actor : Nat) : Effect → Bool
  | .read _ observation => observation.permission.actor == actor
  | _ => true

theorem actual_private_ancestor_run_retains_only_owner_read_effects :
    privateRun.result.frames.all (fun frame => onlyReader 0 frame.effect) = true := by
  decide +kernel

theorem actual_private_ancestor_blocks_the_effective_cwe378_refinement :
    ¬ EffectivelyAccessibleTemporaryFilePermissions (acquisitionModel privateRun)
      (effectiveAccess privateRun) actualPrivateAcquisition := by
  intro weakness
  rcases effective_refinement_requires_the_same_actual_lower_read _ weakness with
    ⟨read, actor, _, _, _⟩
  have same := (List.all_eq_true.mp actual_private_ancestor_run_retains_only_owner_read_effects)
    read.located.frame read.located.actual
  rw [read.read] at same
  have owner : read.observation.permission.actor = 0 := by simpa [onlyReader] using same
  have observer : read.observation.permission.actor = 1 := actor
  omega

theorem actual_public_file_has_the_same_observer_effective_read_refinement :
    EffectivelyAccessibleTemporaryFilePermissions (acquisitionModel publicRun)
      (effectiveAccess publicRun) actualPublicAcquisition := by
  refine ⟨1, .read, ?_, rfl, actualProbeRead, rfl, rfl, ?_⟩
  · refine ⟨actualPublicAcquisition.located.actual, actualPublicAcquisition.acquisition.actual,
      actualPublicAcquisition.sameTemporaryNode, ⟨rfl, actualPublicAcquisition.opened⟩,
      actualPublicAcquisition.relevant, ⟨rfl, rfl, rfl, actualPublicAcquisition.granted⟩, ?_⟩
    rintro ⟨_, _, _, intended⟩
    cases intended
  · decide +kernel

theorem actual_discovery_and_actual_read_construct_distinct_cwe379_witnesses
    (directoryIntent : ExposureEvent publicRun → Nat → Resource → ModeAction → Prop) :
    Nonempty (ExposureEvent publicRun) ∧
      InsecureTemporaryDirectoryPermissions (exposureModel publicRun directoryIntent) actualDiscovery ∧
      InsecureTemporaryDirectoryPermissions (exposureModel publicRun directoryIntent) actualReadExposure ∧
      actualDiscovery.decision.exposure = .existence ∧
      actualReadExposure.decision.exposure = .access .read := by
  exact ⟨⟨actualDiscovery⟩,
    (exposure_weakness_exactly_matches_known_unintended_exposure _ _).2 rfl,
    (exposure_weakness_exactly_matches_known_unintended_exposure _ _).2 rfl, rfl, rfl⟩

theorem actual_probe_and_source_read_witnesses_keep_original_actors_and_origins :
    actualProbeRead.origin = .creationProbe .fileRead ∧
      actualProbeRead.observation.permission.actor = 1 ∧
      actualSourceRead.origin = .source ∧
      actualSourceRead.observation.permission.actor = 0 := by
  exact ⟨rfl, rfl, rfl, rfl⟩



private def duplicateGrantIntent : Request := request
  {(environment noRights) with fileIntent := [((1, 2, .read), false), ((1, 2, .read), false)]}
  (sourceCommands (creation mode0666 mask0022))

theorem duplicate_intent_is_not_defaulted_after_the_real_original_open :
    (summarize (evaluate duplicateGrantIntent)).outcome =
      .error (.scoped (.ambiguousFileIntent 1 2 .read)) ∧
      (evaluate duplicateGrantIntent).committedState.map
        (fun state => state.files.handles.map FileInformationRuntime.Handle.number) = some [5] ∧
      attempts (evaluate duplicateGrantIntent) = [.create, .open] := by
  decide +kernel

private def duplicateExposure : Request := request
  {(environment readSearchRights) with exposureIntent :=
    [((1, 2, .existence), false), ((1, 2, .existence), false)]}
  (sourceCommands (creation mode0666 mask0022))

theorem duplicate_exposure_is_fatal_after_the_real_listing_without_a_denial_fallback :
    (summarize (evaluate duplicateExposure)).outcome =
      .error (.scoped (.ambiguousExposureIntent 1 2 .existence)) ∧
      listings (evaluate duplicateExposure) = [(.creationProbe .parentDiscovery, 1, [20])] ∧
      blocked (evaluate duplicateExposure) = [] := by
  decide +kernel

theorem unknown_membership_is_fatal_after_creation_and_is_never_a_blocked_probe :
    (summarize (evaluate (request {(environment readSearchRights) with memberships := []}
      (sourceCommands (creation mode0666 mask0022))))).outcome =
      .error (.scoped (.unknownMembership 1 0)) ∧
      blocked (evaluate (request {(environment readSearchRights) with memberships := []}
        (sourceCommands (creation mode0666 mask0022)))) = [] := by
  decide +kernel

theorem equal_duplicate_memberships_are_still_fatal_and_never_selected :
    (summarize (evaluate (request {(environment readSearchRights) with
      memberships := [((1, 0), false), ((1, 0), false)]}
      (sourceCommands (creation mode0666 mask0022))))).outcome =
      .error (.scoped (.ambiguousMembership 1 0)) := by
  decide +kernel

theorem a_real_store_identifier_collision_retains_the_original_helper_error :
    (summarize (evaluate {privateParent with store := some createdStore})).outcome =
      .error (.store (.file .duplicateNode)) ∧
      (evaluate {privateParent with store := some createdStore}).committedState.map
        (fun state => state.files.store) = some createdStore := by
  decide +kernel

theorem a_real_child_name_collision_retains_the_original_helper_error :
    (summarize (evaluate {privateParent with
      store := some (initialStore ++ [⟨7, some 1, 20, .data [7]⟩])})).outcome =
      .error (.store (.file .duplicateName)) := by
  decide +kernel

private def aliasEnvironment : Environment :=
  {(environment noRights) with routes := (environment noRights).routes ++
    [([90], .alias [10]), ([91], .alias [10, 20])]}
private def aliasRequest : Request := request aliasEnvironment
  [.create {(creation mode0666 mask0022) with directory := [90]},
   .open [91] 5 .fileRead, .read 5]

theorem creation_and_open_aliases_reuse_the_real_canonical_parent_and_handle :
    (summarize (evaluate aliasRequest)).outcome = .done ∧
      (evaluate aliasRequest).committedState.map (fun state =>
        (state.files.store, state.files.handles)) =
          some (createdStore, [⟨5, [10, 20], 2⟩]) := by
  decide +kernel

theorem missing_creator_is_an_original_typed_failure_before_any_create_commit :
    (summarize (evaluate {privateParent with creator := none})).effects =
      [.attempt .create, .failed .unknownCreator] ∧
      (evaluate {privateParent with creator := none}).committedState.map
        (fun state => state.files.store) = some initialStore := by
  decide +kernel

theorem missing_creation_umask_never_becomes_an_implicit_mask :
    (summarize (evaluate (request (environment noRights)
      [.create {(creation mode0666 mask0022) with umask := none}]))).effects =
      [.attempt .create, .failed (.creationMode 2 .unknownUmask)] := by
  decide +kernel

private def laterEnvironment : Environment :=
  {(environment readSearchRights) with
    routes := (environment readSearchRights).routes ++ [([10, 30], .direct)]
    exposureIntent := (environment readSearchRights).exposureIntent ++
      [((1, 3, .existence), false), ((1, 3, .access .read), false)]}
private def laterRequest : Request := request laterEnvironment
  [.create (creation mode0666 mask0022), .open [10, 20] 5 .fileRead,
   .create {(creation mode0666 mask0022) with name := 30, id := 3, values := [100]}]
private def grantSnapshots (result : Result) : List (Nat × Nat) :=
  result.frames.filterMap fun frame => match frame.effect with
    | .configured decision => some (decision.resource.version, frame.snapshot.environment.controls.length)
    | _ => none
private def oldFileExposureVersions (result : Result) : List Nat :=
  result.frames.filterMap fun frame => match frame.effect with
    | .exposed decision => if decision.file.node.id = 2 then some decision.file.version else none
    | _ => none

theorem later_creation_keeps_old_acquisition_snapshot_and_uses_new_real_exposure_snapshot :
    (summarize (evaluate laterRequest)).outcome = .done ∧
      grantSnapshots (evaluate laterRequest) = [(1, 3)] ∧
      oldFileExposureVersions (evaluate laterRequest) = [1, 1, 2] ∧
      (evaluate laterRequest).committedState.map
        (fun state => (state.version, state.environment.controls.length)) = some (2, 4) := by
  decide +kernel

theorem partial_error_summary_keeps_every_earlier_phase_and_the_original_first_failure :
    (summarize (evaluate partialIntent)).effects =
      [.attempt .create, .created .explicit,
       .blocked .parentDiscovery (.denied 1 1 .read),
       .blocked .fileRead (.denied 1 1 .searchOrExecute),
       .attempt .open, .opened .fileRead, .configured .read true false,
       .failed (.scoped (.unknownFileIntent 1 2 .write))] := by
  decide +kernel



private def privateFileRun : ActualRun := ActualRun.ofRequest privateFile

private def actualPrivateFileCreation : CreationEvidence privateFileRun where
  located := privateFileRun.frameAt ⟨1, by decide +kernel⟩
  creator := 0
  group := 0
  file := actualFile
  directory := actualDirectory
  mode := ⟨.explicit, mode0600, mask0022, mode0600⟩
  created := by decide +kernel
  fileSnapshot := ⟨by decide +kernel, by decide +kernel⟩
  directorySnapshot := ⟨by decide +kernel, by decide +kernel⟩
  parent := actualParent

private def actualPrivateFileListing : ListingEvidence privateFileRun where
  located := privateFileRun.frameAt ⟨2, by decide +kernel⟩
  origin := .creationProbe .parentDiscovery
  observation := listingObservation
  listed := by decide +kernel
  snapshot := ⟨by decide +kernel, by decide +kernel⟩
  lower := by exact exactlyOk _ _ (by decide +kernel)
  original := by decide +kernel

private def actualPrivateFileDiscovery : ExposureEvent privateFileRun where
  located := privateFileRun.frameAt ⟨3, by decide +kernel⟩
  decision := ⟨actualFile, actualDirectory, 1, 2, 1,
    directoryPermission 1 1 readSearchRights .read, .existence, false⟩
  exposed := by decide +kernel
  creation := actualPrivateFileCreation
  creationReference := by decide +kernel
  creationBefore := by decide +kernel
  operationBefore := by decide +kernel
  sameTemporaryNode := by decide +kernel
  sameParent := by decide +kernel
  fileSnapshot := ⟨by decide +kernel, by decide +kernel⟩
  directorySnapshot := ⟨by decide +kernel, by decide +kernel⟩
  parent := actualParent
  permissionActor := by decide +kernel
  permissionNode := by decide +kernel
  granted := by decide +kernel
  permission := by exact exactlyOk _ _ (by decide +kernel)
  knownIntent := by exact exactlyOk _ _ (by decide +kernel)
  enabled := .discovery actualPrivateFileListing (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem real_private0600_file_still_has_a_cwe379_name_witness_without_an_observer_file_grant
    (directoryIntent : ExposureEvent privateFileRun → Nat → Resource → ModeAction → Prop) :
    Nonempty (ExposureEvent privateFileRun) ∧
      InsecureTemporaryDirectoryPermissions (exposureModel privateFileRun directoryIntent)
        actualPrivateFileDiscovery ∧
      configured privateFileRun.result = [] ∧
      blocked privateFileRun.result = [(.fileRead, .denied 1 2 .read)] := by
  refine ⟨⟨actualPrivateFileDiscovery⟩,
    (exposure_weakness_exactly_matches_known_unintended_exposure _ _).2 rfl, ?_⟩
  decide +kernel

end CWE.TemporaryFileExecution.Examples
