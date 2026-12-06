import Vulnology.CWE.FileAccessProperties

namespace CWE.FileAccessExamples
open FileAccessRuntime

def store : FileInformationRuntime.Store :=
  [⟨0,none,0,.directory⟩,⟨1,some 0,10,.directory⟩,
   ⟨2,some 1,20,.data [42]⟩,⟨3,some 1,21,.source [.binding 42]⟩,
   ⟨4,some 0,11,.directory⟩]
def paths : List FileInformationRuntime.Path := [[],[10],[10,20],[10,21],[10,22],[11]]
def policy : Policy where
  files := {
    routes := paths.map (fun path => (path,.direct)) ++ [([99],.alias [10,20])]
    capabilities := paths.flatMap fun path =>
      ([.open,.read,.list,.execute] : List FileInformationRuntime.Access).map fun access => ((7,path,access),true)
    writable := paths.map fun path => (path,true)
    sensitivity := [20,21,22,42,43].map fun value => (value,false)
    informationAuthorization := [20,21,22,42,43].map fun value => ((7,value),true)
    containerAuthorization := paths.map fun path => ((7,path),true)
    intendedSourceAccess := paths.map fun path => ((7,path),true)
    handlers := [([10,21],.raw)]
    documentRoot := some (some [10]) }
  listingIntent := [((7,[10]),true),((7,[11]),true)]
def denyContainer (approved : Policy) (path : FileInformationRuntime.Path) : Policy :=
  let entries := approved.files.containerAuthorization.map fun entry =>
    if entry.1 == (7,path) then (entry.1,false) else entry
  {approved with files := {approved.files with containerAuthorization := entries}}
def deniedFilePolicy : Policy := denyContainer policy [10,20]
def deniedListingPolicy : Policy :=
  {policy with listingIntent := [((7,[10]),false),((7,[11]),true)]}
def deniedDirectoryPolicy : Policy := denyContainer deniedListingPolicy [10]
def request (approved : Policy) (commands : List FileInformationRuntime.Command) : Request :=
  ⟨70,some store,some approved,some 7,commands⟩
def fileRequest : Request := request deniedFilePolicy [.open [10,20] 1,.read 1]
def listingRequest : Request := request deniedListingPolicy [.open [10] 1,.list 1]
def directoryRequest : Request := request deniedDirectoryPolicy [.open [10] 1,.list 1]
def partialRequest : Request := request deniedListingPolicy
  [.write [10,20] (.data [43]),.open [10] 1,.list 1,.write [10,20] (.data [42])]
def ordinaryPartialRequest : Request := request policy
  [.write [10,20] (.data [43]),.open [10,20] 1,.list 1,.write [10,20] (.data [42])]
def execution (protect : Bool) (approved : Policy) (commands : List FileInformationRuntime.Command) : Execution :=
  ⟨protect,request approved commands,approved,7,evaluate protect (request approved commands),rfl,rfl,rfl⟩
def fileRun : Execution := execution false deniedFilePolicy [.open [10,20] 1,.read 1]
def listingRun : Execution := execution false deniedListingPolicy [.open [10] 1,.list 1]
def directoryRun : Execution := execution false deniedDirectoryPolicy [.open [10] 1,.list 1]
def fileResource (version : Nat) : Resource := ⟨version,store,[10,20],⟨2,some 1,20,.data [42]⟩⟩
def directoryResource (version : Nat) : Resource := ⟨version,store,[10],⟨1,some 0,10,.directory⟩⟩

theorem file_node_is_actual_store_member (version : Nat) :
    (fileResource version).node ∈ (fileResource version).snapshot := by simp [fileResource,store]
theorem directory_node_is_actual_store_member (version : Nat) :
    (directoryResource version).node ∈ (directoryResource version).snapshot := by simp [directoryResource,store]

theorem public_file_is_really_accessible_to_denied_actor :
    FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel fileRun) () := by
  refine ⟨fileResource 1,7,?_,?_,?_⟩
  · exact file_node_is_actual_store_member 1
  · exact ⟨rfl,by decide⟩
  · decide

theorem public_contents_do_not_prevent_552 :
    FileInformationRuntime.knownSensitive deniedFilePolicy.files 42 = false ∧
    FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel fileRun) () :=
  ⟨by decide,public_file_is_really_accessible_to_denied_actor⟩

theorem listing_is_actual_complete_resource_index :
    (listingModel listingRun).providedIndex () (directoryResource 2) 7 (children (directoryResource 2)) ∧
    (listingModel listingRun).CompleteIndex (directoryResource 2) (children (directoryResource 2)) := by
  have provided : (listingModel listingRun).providedIndex () (directoryResource 2) 7
      (children (directoryResource 2)) := ⟨rfl,by decide,rfl⟩
  exact ⟨provided,provided_index_is_complete provided⟩

theorem disallowed_index_of_public_resources_is_548 :
    InformationExposureThroughDirectoryListing (listingModel listingRun) () := by
  exact ⟨directoryResource 2,7,children (directoryResource 2),rfl,
    listing_is_actual_complete_resource_index.1,listing_is_actual_complete_resource_index.2,by decide⟩

theorem allowed_container_but_disallowed_listing_is_not_552 :
    ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel listingRun) () := by
  rintro ⟨resource,actor,_,_,denied⟩
  exact approved_container_table_never_projects_as_denied
    (policy := deniedListingPolicy) (by intro entry member; simp [deniedListingPolicy,policy,paths] at member; rcases member with h|h|h|h|h|h <;> simp_all) denied

theorem directory_access_and_index_can_both_be_unauthorized :
    FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel directoryRun) () ∧
    InformationExposureThroughDirectoryListing (listingModel directoryRun) () := by
  constructor
  · exact ⟨directoryResource 1,7,directory_node_is_actual_store_member 1,⟨rfl,by decide⟩,by decide⟩
  · have provided : (listingModel directoryRun).providedIndex () (directoryResource 2) 7
        (children (directoryResource 2)) := ⟨rfl,by decide,rfl⟩
    exact ⟨directoryResource 2,7,children (directoryResource 2),rfl,
      provided,provided_index_is_complete provided,by decide⟩

theorem public_index_includes_every_actual_child_resource :
    children (directoryResource 2) =
      [fileResource 2,⟨2,store,[10,21],⟨3,some 1,21,.source [.binding 42]⟩⟩] := by decide

def emptyListingPolicy : Policy :=
  {policy with listingIntent := [((7,[10]),true),((7,[11]),false)]}
def emptyDirectory : Resource := ⟨2,store,[11],⟨4,some 0,11,.directory⟩⟩
def emptyRun : Execution := execution false emptyListingPolicy [.open [11] 1,.list 1]
theorem disallowed_actual_empty_index_is_still_complete :
    InformationExposureThroughDirectoryListing (listingModel emptyRun) () := by
  have provided : (listingModel emptyRun).providedIndex () emptyDirectory 7 [] := ⟨rfl,by decide,rfl⟩
  exact ⟨emptyDirectory,7,[],rfl,provided,provided_index_is_complete provided,by decide⟩

theorem file_access_permission_does_not_change_index_intent :
    ¬ InformationExposureThroughDirectoryListing (listingModel fileRun) () := by
  rintro ⟨directory,actor,resources,_,_,_,denied⟩
  exact approved_listing_table_never_projects_as_denied (policy := deniedFilePolicy)
    (resources := []) (by intro entry member; simp [deniedFilePolicy,denyContainer,policy] at member; rcases member with h|h <;> simp_all) denied

theorem open_is_actual_access_without_a_completed_read :
    FilesOrDirectoriesAccessibleToUnauthorizedActors
      (fileModel (execution false deniedFilePolicy [.open [10,20] 1])) () := by
  exact ⟨fileResource 1,7,file_node_is_actual_store_member 1,⟨rfl,by decide⟩,by decide⟩

theorem unknown_container_authorization_is_error_not_denial :
    (evaluate false (request {policy with files := {policy.files with containerAuthorization := []}}
      [.open [10,20] 1])).outcome = .error (.file .unknownAuthorization) ∧
    (approval {policy with files := {policy.files with containerAuthorization := []}}
      (.accessible (fileResource 1) 7)).toOption = none := by decide

theorem unknown_listing_intent_is_error_not_denial :
    (evaluate false (request {policy with listingIntent := []} [.open [10] 1,.list 1])).outcome =
      .error .unknownListingIntent ∧
    (approval {policy with listingIntent := []} (.indexed (directoryResource 2) 7 [])).toOption = none := by decide

theorem duplicate_listing_intent_is_ambiguous_even_when_equal :
    (evaluate false (request {policy with listingIntent := [((7,[10]),true),((7,[10]),true)]}
      [.open [10] 1,.list 1])).outcome = .error .ambiguousListingIntent := by decide

theorem unknown_actor_is_retained_as_typed_error :
    (evaluate false {fileRequest with actor := none}).outcome = .error (.file .unknownActor) := rfl

theorem missing_alias_binding_is_error_not_direct_resolution :
    (evaluate false (request {policy with files := {policy.files with routes := []}}
      [.open [10,20] 1])).outcome = .error (.file .unknownAlias) := by decide

def blockedRun : Execution := execution false
  {deniedFilePolicy with files := {deniedFilePolicy.files with capabilities := [((7,[10,20],.open),false)]}}
  [.open [10,20] 1,.read 1]
theorem denied_container_without_actual_access_is_not_552 :
    ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors (fileModel blockedRun) () := by
  rintro ⟨resource,actor,_,⟨_,access⟩,_⟩
  change Event.accessible resource actor ∈ [Event.failed (.file .denied)] at access
  simp at access

theorem failed_listing_never_commits_a_partial_index :
    summarize (evaluate false (request
      {deniedListingPolicy with files := {policy.files with sensitivity := [(20,false)]}}
      [.open [10] 1,.list 1])) =
      ⟨.error (.file .unknownInformation),[.file .opened,.accessible,.failed (.file .unknownInformation)]⟩ := by decide

theorem protection_blocks_unapproved_open_without_committing_handle :
    (evaluate true fileRequest).outcome = .error .containerDenied ∧
    (evaluate true fileRequest).state.files.handles = [] := by decide

theorem authorized_container_listing_requires_its_own_approval :
    (evaluate true listingRequest).outcome = .error .listingDenied ∧
    (evaluate true listingRequest).state.files.handles = [⟨1,[10],1⟩] ∧
    (evaluate true (request deniedListingPolicy [.open [10,20] 1,.read 1])).outcome = .done := by decide

theorem first_approval_error_preserves_actual_write_and_open_and_stops :
    (evaluate true partialRequest).outcome = .error .listingDenied ∧
    (FileInformationRuntime.nodeById (evaluate true partialRequest).state.files.store 2).toOption =
      some ⟨2,some 1,20,.data [43]⟩ ∧
    (evaluate true partialRequest).state.files.handles = [⟨1,[10],1⟩] ∧
    (evaluate true partialRequest).state.version = 2 := by decide

theorem ordinary_interpreter_error_preserves_prior_effects :
    (evaluate false ordinaryPartialRequest).outcome = .error (.file .notDirectory) ∧
    (FileInformationRuntime.nodeById (evaluate false ordinaryPartialRequest).state.files.store 2).toOption =
      some ⟨2,some 1,20,.data [43]⟩ ∧
    (evaluate false ordinaryPartialRequest).state.files.handles = [⟨1,[10,20],2⟩] := by decide

theorem same_path_different_version_is_not_the_same_resource :
    fileResource 1 ≠ fileResource 2 ∧
    ¬ directlyInside (directoryResource 2) (fileResource 1) := by
  constructor
  · intro same
    have versions := congrArg Resource.version same
    contradiction
  · intro same
    have versions := same.1
    contradiction

theorem another_actor_cannot_borrow_access_observation :
    ¬ (fileModel fileRun).accessible () (fileResource 1) 8 := by
  intro borrowed
  have same := access_actor_is_bound borrowed
  contradiction

theorem partial_or_fabricated_index_is_not_a_complete_index :
    ¬ (listingModel listingRun).CompleteIndex (directoryResource 2) [] := by
  intro complete
  have actual := (complete (fileResource 2)).mpr
    (show directlyInside (directoryResource 2) (fileResource 2) from by
      simp [directlyInside,fileResource,directoryResource,store])
  contradiction

theorem approved_listing_is_not_inappropriate :
    ¬ InformationExposureThroughDirectoryListing
      (listingModel (execution true policy [.open [10] 1,.list 1])) () :=
  protected_execution_excludes_inappropriate_complete_index _ rfl

inductive Legal where
  | readFile | readSource | listing | emptyListing | aliasRead | writeRead | createList
  deriving DecidableEq
def legalRequest : Legal → Request
  | .readFile => request policy [.open [10,20] 1,.read 1]
  | .readSource => request policy [.open [10,21] 1,.read 1]
  | .listing => request policy [.open [10] 1,.list 1]
  | .emptyListing => request policy [.open [11] 1,.list 1]
  | .aliasRead => request policy [.open [99] 1,.read 1]
  | .writeRead => request policy [.write [10,20] (.data [43]),.open [10,20] 1,.read 1]
  | .createList => request policy [.create [10] 22 5 (.data [43]),.open [10] 1,.list 1]

theorem protection_completes_all_finite_legal_scenarios (scenario : Legal) :
    (evaluate true (legalRequest scenario)).outcome = .done := by
  cases scenario <;> decide

def createdStore : FileInformationRuntime.Store := store ++ [⟨5,some 1,22,.data [43]⟩]
def createdDirectory : Resource := ⟨3,createdStore,[10],⟨1,some 0,10,.directory⟩⟩
theorem creation_changes_the_real_complete_index :
    Event.indexed createdDirectory 7 (children createdDirectory) ∈
      (evaluate true (legalRequest .createList)).state.trace ∧
    (children createdDirectory).map (fun resource => resource.node.name) = [20,21,22] := by decide

theorem actual_listing_audit_retains_ordered_redacted_events :
    (summarize (evaluate true listingRequest)).events =
      [.file .opened,.accessible,.failed .listingDenied] := by decide

theorem first_error_keeps_every_previous_audit :
    (execute (evaluate true) partialRequest [⟨5,⟨.error (.file .unknownActor),[.failed (.file .unknownActor)]⟩⟩]).2 =
      [⟨5,⟨.error (.file .unknownActor),[.failed (.file .unknownActor)]⟩⟩,
       ⟨partialRequest.occurrence,summarize (evaluate true partialRequest)⟩] := rfl

end CWE.FileAccessExamples
