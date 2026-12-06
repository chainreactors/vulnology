import VulnologyExamples.BackupFileExamples
import VulnologyExamples.BackupFileModelExamples

/-! Additional source-batch controls over the frozen canonical backup core.
These observations never merge frames, stale snapshots, or independent intent. -/
namespace CWE.BackupFileSourceExamples
open BackupFileRuntime BackupFileExamples

def rawContext : BackupFileRuntime.Context :=
  {context with handlers := [([1,3],.raw),([2,9],.raw)]}
def readable : ActualRun := workflow (some rawContext) [publicCopy,listing,reading]

def contentSuccesses (events : List Trace) : List Nat :=
  events.filterMap fun event => match event with
    | .content index receipt => match receipt.outcome with
      | .obtained _ => some index | .blocked _ => none
    | _ => none

theorem actual_raw_backup_read_returns_original_body :
    readable.result.state.store = publicAfter ∧ readable.result.state.version = 1 ∧
    readable.result.state.failure = none ∧ readable.result.state.pending = [] ∧
    contentSuccesses readable.result.state.trace = [2] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_raw_contents_refine_same_boundary_literal :
    ∃ model, observeContents readable key [] = (.ok model,[]) ∧
      ExposureOfBackupFileWithContentRead model 0 := by
  refine ⟨_,rfl,publicResource,sourceResource,publicDirectory,.directory,9,?_,?_⟩
  · refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,?_⟩,
      ⟨rfl,rfl,rfl,⟨⟨[2],.directory,[9]⟩,rfl⟩⟩,rfl⟩
    unfold FileAccessRuntime.directlyInside
    exact ⟨rfl,rfl,by simp [publicResource,publicDirectory,publicAfter],rfl,rfl⟩
  · refine ⟨rfl,rfl,rfl,2,
      ⟨1,9,publicResource,.obtained ⟨[2,9],originalBody,[7,8]⟩⟩,
      ⟨[2,9],originalBody,[7,8]⟩,?_,rfl,rfl⟩
    repeat first | exact List.Mem.head _ | apply List.Mem.tail

def authorized : ActualRun := workflow
  (some {context with containerIntent := [((9,[2]),true)]}) [publicCopy,listing]

theorem authorized_access_preserves_real_copy_and_listing :
    authorized.result.state.store = publicAfter ∧
    authorized.result.state.copies.length = 1 ∧ authorized.result.state.failure = none := by
  exact ⟨rfl,rfl,rfl⟩

theorem accessible_authorized_container_is_not_literal_530 :
    ∃ model, observeLiteral authorized key [] = (.ok model,[]) ∧
      ¬ ExposureOfBackupFile model 0 := by
  refine ⟨_,rfl,?_⟩
  rintro ⟨_,_,container,_,actor,_,_,_,access,denied⟩
  rcases access with ⟨_,sameContainer,sameActor,_⟩
  subst container
  subst actor
  change (some true : Option Bool) = some false at denied
  cases denied

def splitRead : ActualRun := capture before []
  [⟨some rawContext,request [publicCopy,listing]⟩,
   ⟨some rawContext,⟨1,some [reading]⟩⟩]
def firstFrame : Frame := (splitRead.frames[0]?).get (by rfl)

theorem later_frame_read_is_real_but_not_in_original_frame :
    contentSuccesses splitRead.result.state.trace = [0] ∧
    contentSuccesses firstFrame.events = [] := by
  exact ⟨rfl,rfl⟩

theorem content_read_from_later_frame_cannot_refine_original_observation :
    ∃ model, observeContents splitRead key [] = (.ok model,[]) ∧
      ¬ ExposureOfBackupFileWithContentRead model 0 := by
  refine ⟨_,rfl,?_⟩
  apply no_content_reads_excludes_content_refinement
  intro backup actor
  rintro ⟨_,_,_,index,receipt,artifact,present,_,obtained⟩
  change .content index receipt ∈ firstFrame.events at present
  have member : index ∈ contentSuccesses firstFrame.events := by
    apply List.mem_filterMap.mpr
    refine ⟨.content index receipt,present,?_⟩
    change (match receipt.outcome with | .obtained _ => some index | .blocked _ => none) = some index
    rw [obtained]
  have empty : contentSuccesses firstFrame.events = [] := rfl
  rw [empty] at member
  cases member

def unknownJob : ActualRun :=
  workflow (some {context with jobs := []}) [publicCopy,listing]
def duplicateJob : ActualRun :=
  workflow (some {context with jobs := context.jobs ++ [(1,⟨1,[1,3]⟩)]}) [publicCopy,listing]
def unknownActor : ActualRun := workflow (some context) [publicCopy,.list 1 none,reading]
def duplicateIntent : ActualRun :=
  workflow (some {context with containerIntent := context.containerIntent ++ [((9,[2]),false)]})
    [publicCopy,listing,reading]

theorem unknown_or_duplicate_host_metadata_are_exact_errors :
    unknownJob.result.state.failure = some .unknownJob ∧
    unknownJob.result.state.store = before ∧
    duplicateJob.result.state.failure = some .ambiguousJob ∧
    duplicateJob.result.state.store = before ∧
    unknownActor.result.state.failure = some .unknownActor ∧
    unknownActor.result.state.store = publicAfter ∧
    duplicateIntent.result.state.failure = some .ambiguousContainerIntent ∧
    duplicateIntent.result.state.store = publicAfter ∧
    duplicateIntent.result.state.pending = [reading] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def unknownCapability : ActualRun := workflow
  (some {context with capabilities := context.capabilities.filter fun entry => entry.1 != (9,[2],.list)})
  [publicCopy,listing,reading]
def duplicateCapability : ActualRun := workflow
  (some {context with capabilities := context.capabilities ++ [((9,[2],.open),true)]})
  [publicCopy,listing,reading]

theorem unknown_or_equal_duplicate_capabilities_never_default_to_access :
    unknownCapability.result.state.failure = some (.file .unknownPermission) ∧
    duplicateCapability.result.state.failure = some (.file .ambiguousPermission) ∧
    unknownCapability.result.state.store = publicAfter ∧
    duplicateCapability.result.state.store = publicAfter ∧
    unknownCapability.result.state.pending = [reading] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem unknown_or_ambiguous_raw_access_has_retained_inspection_diagnostics :
    (observeLiteral unknownCapability key []).2 = [⟨.literal,key,.file .unknownPermission⟩] ∧
    (observeLiteral duplicateCapability key []).2 = [⟨.literal,key,.file .ambiguousPermission⟩] := by
  exact ⟨rfl,rfl⟩

def unknownRoute : ActualRun := workflow
  (some {context with routes := context.routes.filter fun entry => entry.1 != [1,3]}) [publicCopy,listing]
def duplicateRoute : ActualRun := workflow
  (some {context with routes := context.routes ++ [([1,3],.direct)]}) [publicCopy,listing]

theorem unknown_and_equal_duplicate_source_routes_fail_before_copy :
    unknownRoute.result.state.failure = some (.file .unknownAlias) ∧
    duplicateRoute.result.state.failure = some (.file .ambiguousAlias) ∧
    unknownRoute.result.state.store = before ∧ duplicateRoute.result.state.store = before ∧
    unknownRoute.result.state.version = 0 ∧ duplicateRoute.result.state.version = 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def unknownHandler : ActualRun := workflow
  (some {context with handlers := [([1,3],.raw)]}) [publicCopy,listing,reading]
def duplicateHandler : ActualRun := workflow
  (some {context with handlers := context.handlers ++ [([2,9],.protectSource)]}) [publicCopy,listing,reading]

theorem raw_handler_errors_remain_distinct_from_directory_access :
    unknownHandler.result.state.failure = some (.file .unknownHandler) ∧
    duplicateHandler.result.state.failure = some (.file .ambiguousHandler) ∧
    unknownHandler.result.state.store = publicAfter ∧ duplicateHandler.result.state.store = publicAfter ∧
    (observeContents unknownHandler key []).2 = [⟨.contents,key,.file .unknownHandler⟩] ∧
    (observeContents duplicateHandler key []).2 = [⟨.contents,key,.file .ambiguousHandler⟩] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def deniedWrite : ActualRun := workflow
  (some {context with writable := [([2],false)]}) [publicCopy,listing]
def unknownWrite : ActualRun := workflow
  (some {context with writable := []}) [publicCopy,listing]
def duplicateWrite : ActualRun := workflow
  (some {context with writable := context.writable ++ [([2],true)]}) [publicCopy,listing]

theorem create_permission_failures_preserve_actual_source_read :
    deniedWrite.result.state.failure = some (.store (.file .denied)) ∧
    unknownWrite.result.state.failure = some (.store (.file .unknownPermission)) ∧
    duplicateWrite.result.state.failure = some (.store (.file .ambiguousPermission)) ∧
    deniedWrite.result.state.store = before ∧ unknownWrite.result.state.store = before ∧
    duplicateWrite.result.state.store = before ∧
    (summary deniedWrite.result.state).trace =
      [.attempt,.stage .copy,.sourceRead .obtained,.error (.store (.file .denied))] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def ordinaryNamed : ActualRun := capture publicAfter [] [⟨some context,request [listing]⟩]

theorem an_existing_name_or_equal_body_does_not_supply_backup_origin :
    ordinaryNamed.result.state.store = publicAfter ∧ ordinaryNamed.result.state.copies = [] ∧
    ordinaryNamed.result.state.failure = some .unknownReference ∧
    (observeLiteral ordinaryNamed ⟨0,0⟩ []).2 = [⟨.literal,⟨0,0⟩,.notDirectoryObservation⟩] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def changedAfterList : ActualRun := workflow (some context) [publicCopy,listing,secondCopy]

theorem a_later_store_version_cannot_supply_the_selected_boundary :
    changedAfterList.result.state.version = 2 ∧
    (observeLiteral changedAfterList key []).2 = [⟨.literal,key,.staleReference⟩] := by
  exact ⟨rfl,rfl⟩

def historical : ActualRun := capture before []
  [⟨some context,request [publicCopy,listing]⟩,
   ⟨some context,⟨1,some [secondCopy]⟩⟩]

theorem a_later_copy_does_not_rewrite_the_original_frame :
    historical.result.state.version = 2 ∧
    (observeLiteral historical key []).1.toOption.isSome = true := by
  exact ⟨rfl,rfl⟩

end CWE.BackupFileSourceExamples
