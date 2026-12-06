import Vulnology.Mod.FileInformationRuntime

namespace CWE.FileInformationExamples
open FileInformationRuntime

macro "file_information_decide" : tactic => `(tactic|
  (try dsimp only [fileModel,sourceModel,webModel,contentModel,
    InformationContent.SensitiveAt,FileInformation.exposure]
   decide))

def paths : List Path := [[], [10], [11], [10,20], [10,21], [10,22], [11,20], [10,777], [10,23]]
def store : Store := [⟨0,none,0,.directory⟩, ⟨1,some 0,10,.directory⟩,
  ⟨2,some 1,20,.data []⟩, ⟨3,some 1,21,.source []⟩,
  ⟨4,some 0,11,.directory⟩, ⟨5,some 4,20,.data []⟩,
  ⟨6,some 1,22,.source [.include [10,21]]⟩]
def classifications : List (Nat × Bool) :=
  [(0,false),(10,false),(11,false),(20,false),(21,false),(22,false),(23,false),
   (42,false),(99,false),(777,true),(888,true)]
def policy : Policy := {
  routes := paths.map (fun path => (path, .direct)) ++ [([99], .alias [10,20]), ([98], .alias [10])]
  capabilities := paths.flatMap (fun path => [.open,.read,.list,.execute].map fun access => ((7,path,access),true))
  writable := paths.map fun path => (path,true)
  sensitivity := classifications
  informationAuthorization := classifications.map fun pair => ((7,pair.1),!pair.2)
  containerAuthorization := paths.map fun path => ((7,path),true)
  intendedSourceAccess := paths.map fun path => ((7,path),false)
  handlers := paths.map fun path => (path,.raw)
  documentRoot := some (some [10])
}
def request (commands : List Command) : Request := ⟨81,some store,some policy,some 7,commands⟩
def fileRequest := request [.write [10,20] (.data [777,42]), .open [10,20] 0, .read 0]
def includeRequest := request [.write [10,21] (.source [.binding 777,.emit 42]),
  .include [10,22] [10,21], .open [10,21] 0, .read 0]
def directoryRequest := request [.create [10] 777 7 (.data [42]), .open [10] 0, .list 0]
def noReadRequest := request [.write [10,21] (.source [.binding 777,.emit 42]), .include [10,22] [10,21]]
def outsideRequest := request [.write [11,20] (.data [777,42]), .open [11,20] 0, .read 0]
def aliasRequest := request [.write [99] (.data [777,42]), .open [99] 0, .read 0]
def publicIntentPolicy : Policy := {policy with intendedSourceAccess := paths.map fun path => ((7,path),true)}
def publicIntentRequest : Request := {includeRequest with policy := some publicIntentPolicy}
def containerDeniedPolicy : Policy := {policy with containerAuthorization := paths.map fun path => ((7,path),false)}
def containerDeniedRequest : Request := {includeRequest with policy := some containerDeniedPolicy}
def authorizedPolicy : Policy := {policy with informationAuthorization := classifications.map fun pair => ((7,pair.1),true)}
def authorizedRequest : Request := {includeRequest with policy := some authorizedPolicy}
def protectedPolicy : Policy := {policy with handlers := paths.map fun path => (path,.protectSource)}
def protectedRequest : Request := {includeRequest with policy := some protectedPolicy}
def handledRequest : Request := {request [.write [10,21] (.source [.binding 777,.emit 42]),
    .include [10,22] [10,21], .open [10,22] 0, .execute 0 3] with policy := some protectedPolicy}
def existingSourceStore : Store := replace store 3 (.source [.binding 777,.emit 42])
def existingRequest : Request := {request [.include [10,22] [10,21], .open [10,21] 0, .read 0] with store := some existingSourceStore}
def partialRequest := request [.write [10,20] (.data [777,42]), .open [10,20] 0, .read 0,
  .read 9, .write [10,20] (.data [888])]

def execution (scrub : Bool) (commands : List Command) : Execution :=
  ⟨scrub,request commands,policy,7,evaluate scrub (request commands),rfl,rfl,rfl⟩
def bound (scrub : Bool) (request : Request) (policy : Policy)
    (policyBound : request.policy = some policy) (actorBound : request.actor = some 7) : Execution :=
  ⟨scrub,request,policy,7,evaluate scrub request,policyBound,actorBound,rfl⟩
def fileRun := bound false fileRequest policy rfl rfl
def includeRun := bound false includeRequest policy rfl rfl
def directoryRun := bound false directoryRequest policy rfl rfl
def noReadRun := bound false noReadRequest policy rfl rfl
def outsideRun := bound false outsideRequest policy rfl rfl
def aliasRun := bound false aliasRequest policy rfl rfl
def publicIntentRun := bound false publicIntentRequest publicIntentPolicy rfl rfl
def containerDeniedRun := bound false containerDeniedRequest containerDeniedPolicy rfl rfl
def authorizedRun := bound false authorizedRequest authorizedPolicy rfl rfl
def protectedRun := bound false protectedRequest protectedPolicy rfl rfl
def handledRun := bound false handledRequest protectedPolicy rfl rfl
def existingRun := bound false existingRequest policy rfl rfl
def partialRun := bound false partialRequest policy rfl rfl
def fileArtifact : Artifact := ⟨[10,20],.data [777,42],[777,42]⟩
def sourceArtifact : Artifact := ⟨[10,21],.source [.binding 777,.emit 42],[777,42]⟩
def directoryArtifact : Artifact := ⟨[10],.directory,[20,21,22,777]⟩

theorem file_538 : SensitiveInformationInAccessibleFile (fileModel fileRun) () := by
  exact ⟨fileArtifact,777,7,by file_information_decide⟩
theorem source_540 : SensitiveInformationInSource (sourceModel includeRun) () := by
  exact ⟨sourceArtifact,777,7,by file_information_decide⟩
theorem include_541 : SensitiveInformationInInclude (sourceModel includeRun) () := by
  exact ⟨sourceArtifact,777,7,by file_information_decide⟩
theorem webroot_219 : SensitiveFileUnderWebRoot (webModel fileRun) () := by
  refine ⟨fileArtifact,777,?_,?_,?_,?_⟩
  · file_information_decide
  · file_information_decide
  · file_information_decide
  · exact ⟨7,by file_information_decide⟩
theorem directory_names_are_real_information :
    SensitiveInformationInAccessibleFile (fileModel directoryRun) () := by
  exact ⟨directoryArtifact,777,7,by file_information_decide⟩
theorem actual_read_exposes_same_information :
    ExposureOfSensitiveInformation (fileModel fileRun).exposure () := by
  exact ⟨fileArtifact,777,7,by file_information_decide⟩
theorem placement_and_source_access_do_not_require_read :
    SensitiveInformationInSource (sourceModel noReadRun) () ∧
    SensitiveInformationInInclude (sourceModel noReadRun) () ∧
    SensitiveFileUnderWebRoot (webModel noReadRun) () := by
  refine ⟨⟨sourceArtifact,777,7,by file_information_decide⟩,
    ⟨sourceArtifact,777,7,by file_information_decide⟩,⟨sourceArtifact,777,?_,?_,?_,?_⟩⟩
  · file_information_decide
  · file_information_decide
  · file_information_decide
  · exact ⟨7,by file_information_decide⟩
theorem no_read_means_no_actual_exposure :
    ¬ ExposureOfSensitiveInformation (fileModel noReadRun).exposure () := by
  have trace : noReadRun.result.state.trace =
      [.placed sourceArtifact (replace store 3 (.source [.binding 777,.emit 42])) .available true,
       .included [10,21]] := by rfl
  rintro ⟨artifact,information,actor,_,read,_⟩
  have impossible := read.1
  change wasRead noReadRun.result.state.trace artifact actor = true at impossible
  rw [trace] at impossible
  simp [wasRead] at impossible

theorem alias_and_document_root_use_actual_tree :
    (resolve policy store [99]).toOption = some ⟨[10,20],⟨2,some 1,20,.data []⟩⟩ ∧
    underRoot policy store ⟨[11,20],⟨5,some 4,20,.data []⟩⟩ = .ok false ∧
    (evaluate false aliasRequest).outcome = .done := ⟨rfl,rfl,rfl⟩

theorem first_error_preserves_writes_reads_and_stops_later_write :
    partialRun.result.outcome = .error .unknownHandle ∧
    (nodeById partialRun.result.state.store 2).toOption = some ⟨2,some 1,20,.data [777,42]⟩ ∧
    partialRun.result.state.trace.getLast? = some (.failed .unknownHandle) ∧
    wasRead partialRun.result.state.trace fileArtifact 7 = true ∧
    partialRun.result.state.trace.length = 4 := by file_information_decide

inductive Legal where | file | source | include | directory | outside | alias | handled deriving DecidableEq
def legalCommands : Legal → List Command
  | .file => fileRequest.commands | .source => [.write [10,21] (.source [.binding 777,.emit 42]),.open [10,21] 0,.read 0]
  | .include => includeRequest.commands
  | .directory => [.create [10] 23 7 (.data [777,42]),.open [10] 0,.list 0]
  | .outside => outsideRequest.commands | .alias => aliasRequest.commands
  | .handled => handledRequest.commands
def legalRequest (scenario : Legal) : Request :=
  if scenario = .handled then handledRequest else request (legalCommands scenario)
theorem repaired_all_finite_legal_scenarios_available (scenario : Legal) :
    (evaluate true (legalRequest scenario)).outcome = .done := by
  cases scenario <;> file_information_decide
theorem repaired_really_changes_stored_and_returned_contents :
    (nodeById (evaluate true fileRequest).state.store 2).toOption = some ⟨2,some 1,20,.data [42]⟩ ∧
    wasRead (evaluate true fileRequest).state.trace ⟨[10,20],.data [42],[42]⟩ 7 = true := by file_information_decide
theorem repaired_preexisting_secret_read_is_rejected :
    (evaluate true existingRequest).outcome = .error .sensitiveOutput := by file_information_decide

theorem public_source_intent_excludes_540_but_not_541 :
    ¬ SensitiveInformationInSource (sourceModel publicIntentRun) () ∧
    SensitiveInformationInInclude (sourceModel publicIntentRun) () := by
  refine ⟨?_,⟨sourceArtifact,777,7,by file_information_decide⟩⟩
  rintro ⟨actual,information,actor,content,_,intent,provided⟩
  have same := produced_artifact_is_actual_artifact
    (execution := publicIntentRun) (target := sourceArtifact) (by file_information_decide) content.2.1
  subst actual
  have actorIs := accessible_actor_is_bound_actor provided.2
  change actor = 7 at actorIs
  subst actor
  have allowed : (sourceModel publicIntentRun).intendedSourceAccess 7 sourceArtifact = some true := rfl
  rw [allowed] at intent
  contradiction

theorem authorization_of_information_excludes_538_and_219_but_not_540 :
    ¬ SensitiveInformationInAccessibleFile (fileModel authorizedRun) () ∧
    ¬ SensitiveFileUnderWebRoot (webModel authorizedRun) () ∧
    SensitiveInformationInSource (sourceModel authorizedRun) () := by
  have approved : ∀ actor information,
      decision (actor,information) authorizedPolicy.informationAuthorization ≠ some false := by
    intro actor information
    apply approved_information_is_never_projected_as_denied
    intro entry member
    rcases List.mem_map.mp member with ⟨original,_,same⟩
    subst entry
    rfl
  refine ⟨?_,?_,⟨sourceArtifact,777,7,by file_information_decide⟩⟩
  · rintro ⟨actual,information,actor,_,_,_,_,denied⟩
    exact approved actor information denied
  · rintro ⟨actual,information,_,_,_,actor,_,denied⟩
    exact approved actor information denied

theorem container_denial_does_not_automatically_authorize_information :
    ¬ SensitiveInformationInAccessibleFile (fileModel containerDeniedRun) () ∧
    SensitiveFileUnderWebRoot (webModel containerDeniedRun) () := by
  refine ⟨?_,⟨sourceArtifact,777,?_,?_,?_,?_⟩⟩
  · rintro ⟨actual,information,actor,content,_,access,allowed,_⟩
    have same := produced_artifact_is_actual_artifact
      (execution := containerDeniedRun) (target := sourceArtifact) (by file_information_decide) content.2.1
    subst actual
    have actorIs := accessible_actor_is_bound_actor access
    change actor = 7 at actorIs
    subst actor
    have denied : (fileModel containerDeniedRun).containerAuthorization 7 sourceArtifact = some false := rfl
    rw [denied] at allowed
    contradiction
  · file_information_decide
  · file_information_decide
  · file_information_decide
  · exact ⟨7,by file_information_decide⟩

theorem outside_tree_excludes_219_while_file_access_remains :
    ¬ SensitiveFileUnderWebRoot (webModel outsideRun) () ∧
    SensitiveInformationInAccessibleFile (fileModel outsideRun) () := by
  let outside : Artifact := ⟨[11,20],.data [777,42],[777,42]⟩
  refine ⟨?_,⟨outside,777,7,by file_information_decide⟩⟩
  rintro ⟨actual,information,content,_,under,_⟩
  have same := produced_artifact_is_actual_artifact
    (execution := outsideRun) (target := outside) (by file_information_decide) content.2.1
  subst actual
  have excluded : ¬ (webModel outsideRun).underDocumentRoot () outside := by file_information_decide
  exact excluded under

theorem protected_handler_blocks_raw_source_and_preserves_placement :
    protectedRun.result.outcome = .error .sourceProtected ∧
    wasPlaced protectedRun.result.state.trace sourceArtifact = true ∧
    accessible protectedRun sourceArtifact 7 = false ∧
    wasRead protectedRun.result.state.trace sourceArtifact 7 = false := by file_information_decide

theorem actual_execution_output_is_not_raw_source_access :
    handledRun.result.outcome = .done ∧
    handledRun.result.state.trace.contains (.executed 7 [10,22] [42]) = true ∧
    accessible handledRun sourceArtifact 7 = false ∧
    wasRead handledRun.result.state.trace sourceArtifact 7 = false := by file_information_decide

theorem execution_budget_failure_commits_no_buffer_and_preserves_prior_commands :
    (evaluate false {handledRequest with commands := handledRequest.commands.dropLast ++ [.execute 0 0]}).outcome = .error .executionBudget ∧
    (evaluate false {handledRequest with commands := handledRequest.commands.dropLast ++ [.execute 0 0]}).state.trace.map summarizeEvent =
      [.placed (.blocked .sourceProtected),.included,.opened,.failed .executionBudget] := by file_information_decide

theorem preexisting_source_access_is_not_a_new_placement :
    SensitiveInformationInSource (sourceModel existingRun) () ∧
    wasPlaced existingRun.result.state.trace sourceArtifact = false := by
  exact ⟨⟨sourceArtifact,777,7,by file_information_decide⟩,by file_information_decide⟩

def metadataFailures : List (Request × Failure) := [
  ({fileRequest with store := none},.unknownStore),
  ({fileRequest with policy := none},.unknownPolicy),
  ({fileRequest with actor := none},.unknownActor),
  ({fileRequest with policy := some {policy with routes := []}},.unknownAlias),
  ({fileRequest with policy := some {policy with routes := ([10,20],.direct) :: policy.routes}},.ambiguousAlias),
  ({fileRequest with policy := some {policy with sensitivity := []}},.unknownInformation),
  ({fileRequest with policy := some {policy with sensitivity := (777,true) :: policy.sensitivity}},.ambiguousInformation),
  ({fileRequest with policy := some {policy with informationAuthorization := []}},.unknownAuthorization),
  ({fileRequest with policy := some {policy with containerAuthorization := []}},.unknownAuthorization),
  ({fileRequest with policy := some {policy with intendedSourceAccess := []}},.unknownSourceIntent),
  ({fileRequest with policy := some {policy with writable := []}},.unknownPermission),
  ({fileRequest with policy := some {policy with capabilities := []}},.unknownPermission),
  ({fileRequest with policy := some {policy with documentRoot := none}},.unknownDocumentRoot),
  ({includeRequest with policy := some {policy with handlers := []}},.unknownHandler),
  ({fileRequest with policy := some {policy with routes :=
      (([10,20],.alias [99]) :: (policy.routes.filter (fun entry => entry.1 != [10,20])))}},.unsupportedAlias)
]
theorem all_unknown_and_ambiguous_evidence_is_explicit :
    metadataFailures.all (fun entry => decide ((evaluate false entry.1).outcome = .error entry.2)) = true := by
  file_information_decide

theorem missing_path_is_not_an_empty_file :
    (evaluate false (request [.write [10,23] (.data [42])])).outcome = .error .unknownPath := by file_information_decide

theorem known_denial_is_retained_as_exact_failed_operation :
    (evaluate false {fileRequest with policy := some {policy with writable := paths.map fun path => (path,false)}}).state.trace =
      [.failed .denied] := by file_information_decide

end CWE.FileInformationExamples
