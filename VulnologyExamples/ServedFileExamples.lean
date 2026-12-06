import Vulnology.Mod.ServedFileRuntime

namespace CWE.ServedFileExamples
open ServedFileRuntime

def store : FileInformationRuntime.Store :=
  [⟨0,none,0,.directory⟩,⟨1,some 0,10,.directory⟩,⟨2,some 0,11,.directory⟩,
   ⟨3,some 1,20,.source []⟩,⟨4,some 2,21,.data []⟩,
   ⟨5,some 0,12,.directory⟩,⟨6,some 5,21,.data []⟩,
   ⟨7,some 1,22,.source []⟩,⟨8,some 1,23,.source []⟩]
def paths : List FileInformationRuntime.Path :=
  [[],[10],[11],[12],[10,20],[11,21],[12,21],[10,22],[10,23],[10,21]]
def policy : Policy where
  files := {
    routes := paths.map fun path => (path,.direct)
    capabilities := paths.flatMap fun path =>
      ([.open,.read,.list,.execute] : List FileInformationRuntime.Access).map fun access => ((7,path,access),true)
    writable := paths.map fun path => (path,true)
    sensitivity := [(777,true)] ++ [20,21,22,23,42,43].map (fun value => (value,false))
    informationAuthorization := [((7,777),false)] ++ [20,21,22,23,42,43].map (fun value => ((7,value),true))
    containerAuthorization := paths.map fun path => ((7,path),true)
    intendedSourceAccess := paths.map fun path => ((7,path),false)
    handlers := []
    documentRoot := none }
  roots := fun host => some (some (match host with | .ftp => [11] | .web => [10]))
  names := [(20,"app.inc"),(21,"secret.dat"),(22,"app.php"),(23,"CAP.INC")]
  catalog := some [(.suffix "inc",.unhandled),(.suffix "dat",.specific .raw),
    (.suffix "php",.specific .preprocess),(.suffix "INC",.unhandled),(.absent,.specific .raw)]
  default := some .raw
  serviceCapabilities := [.ftp,.web].flatMap fun host =>
    paths.flatMap fun path =>
      ([.open,.read,.list,.execute] : List FileInformationRuntime.Access).map fun access => ((host,7,path,access),true)
def handledPolicy : Policy :=
  {policy with catalog := some [(.suffix "inc",.specific .preprocess),(.suffix "dat",.specific .raw),
    (.suffix "php",.specific .preprocess),(.suffix "INC",.unhandled),(.absent,.specific .raw)]}
def denyDefaultPolicy : Policy := {policy with default := some .deny}
def source : FileInformationRuntime.Body := .source [.binding 777,.emit 42]
def request (approved : Policy) (commands : List Command) : Request := ⟨80,some store,some approved,some 7,commands⟩
def ftpRequest : Request := request policy [.write [11,21] (.data [777])]
def webRequest : Request := request policy [.write [10,20] source]
def rawRequest : Request := request policy [.write [10,20] source,.open .web [10,20] 1,.serve .web 1 4]
def processedRequest : Request := request handledPolicy [.write [10,20] source,.open .web [10,20] 1,.serve .web 1 4]
def deniedRequest : Request := request denyDefaultPolicy [.write [10,20] source,.open .web [10,20] 1,.serve .web 1 4]
def ftpOnlyPolicy : Policy := {policy with
  roots := fun host => some (match host with | .ftp => some [11] | .web => none)
  catalog := none
  default := none}
def ftpOnlyRequest : Request := request ftpOnlyPolicy
  [.write [11,21] (.data [42]),.open .ftp [11,21] 1,.serve .ftp 1 4]
def execution (protect : Bool) (approved : Policy) (commands : List Command) : Execution :=
  ⟨protect,request approved commands,approved,7,evaluate protect (request approved commands),rfl,rfl,rfl⟩
def ftpRun : Execution := execution false policy [.write [11,21] (.data [777])]
def webRun : Execution := execution false policy [.write [10,20] source]
def deniedRun : Execution := execution false denyDefaultPolicy
  [.write [10,20] source,.open .web [10,20] 1,.serve .web 1 4]
def ftpPlacement : Placement :=
  ⟨⟨1,FileInformationRuntime.replace store 4 (.data [777]),
    ⟨[11,21],.data [777],[777]⟩,"secret.dat",.suffix "dat"⟩,true,false,some .available,none⟩
def webPlacement : Placement :=
  ⟨⟨1,FileInformationRuntime.replace store 3 source,
    ⟨[10,20],source,[777,42]⟩,"app.inc",.suffix "inc"⟩,
    false,true,none,some ⟨.suffix "inc",.unhandled,.raw⟩⟩
def deniedPlacement : Placement :=
  {webPlacement with selection := some ⟨.suffix "inc",.unhandled,.denied⟩}
def publicRequest : Request := request policy [.write [10,20] (.data [42])]
def publicRun : Execution := execution false policy [.write [10,20] (.data [42])]
def publicPlacement : Placement :=
  ⟨⟨1,FileInformationRuntime.replace store 3 (.data [42]),
    ⟨[10,20],.data [42],[42]⟩,"app.inc",.suffix "inc"⟩,
    false,true,none,some ⟨.suffix "inc",.unhandled,.raw⟩⟩
def privateFtpPolicy : Policy :=
  let capabilities := policy.serviceCapabilities.map fun entry =>
    if entry.1 == (.ftp,7,[11,21],FileInformationRuntime.Access.read) then (entry.1,false) else entry
  {policy with serviceCapabilities := capabilities}
def privateFtpRequest : Request := request privateFtpPolicy [.write [11,21] (.data [777])]
def privateFtpRun : Execution := execution true privateFtpPolicy [.write [11,21] (.data [777])]
def partialRequest : Request := request handledPolicy
  [.write [10,20] source,.open .web [10,20] 1,.serve .web 1 0,.write [10,20] (.data [43])]

theorem actual_sensitive_ftp_storage_is_220_without_a_read :
    SensitiveFileUnderFtpRoot (ftpModel ftpRun) () :=
  actual_sensitive_ftp_placement_satisfies_220 ftpRun ftpPlacement 777
    (by decide) rfl (by decide) (by decide) rfl rfl (by decide)
theorem actual_unhandled_code_under_web_root_is_433 :
    UnparsedRawWebContentDelivery (webModel webRun) () :=
  actual_unhandled_web_placement_satisfies_433 webRun webPlacement
    ⟨.suffix "inc",.unhandled,.raw⟩ (by decide) rfl rfl rfl rfl rfl
theorem known_unhandled_with_deny_default_remains_433_after_delivery_failure :
    UnparsedRawWebContentDelivery (webModel deniedRun) () :=
  actual_unhandled_web_placement_satisfies_433 deniedRun deniedPlacement
    ⟨.suffix "inc",.unhandled,.denied⟩ (by decide) rfl rfl rfl rfl rfl
theorem nonsensitive_raw_content_also_satisfies_433 :
    UnparsedRawWebContentDelivery (webModel publicRun) () ∧
    FileInformationRuntime.knownSensitive policy.files 42 = false := by
  exact ⟨actual_unhandled_web_placement_satisfies_433 publicRun publicPlacement
    ⟨.suffix "inc",.unhandled,.raw⟩ (by decide) rfl rfl rfl rfl rfl,by decide⟩
theorem ftp_information_denial_does_not_invent_file_denial_for_552 :
    ¬ FilesOrDirectoriesAccessibleToUnauthorizedActors (ftpAccessModel ftpRun) () := by
  rintro ⟨resource,actor,_,_,denied⟩
  apply FileInformationRuntime.approved_information_is_never_projected_as_denied (entries := policy.files.containerAuthorization) ?_ denied
  intro entry member
  change entry ∈ paths.map (fun path => ((7,path),true)) at member
  rcases List.mem_map.mp member with ⟨path,_,same⟩
  cases same
  rfl

theorem roots_are_independently_bound :
    inside policy .ftp store ⟨[11,21],⟨4,some 2,21,.data []⟩⟩ = .ok true ∧
    inside policy .web store ⟨[11,21],⟨4,some 2,21,.data []⟩⟩ = .ok false := by constructor <;> rfl
theorem extension_is_parsed_case_sensitively_from_the_actual_name :
    (select policy 20).toOption = some ⟨.suffix "inc",.unhandled,.raw⟩ ∧
    (select handledPolicy 20).toOption = some ⟨.suffix "inc",.specific .preprocess,.processed⟩ ∧
    (select handledPolicy 23).toOption = some ⟨.suffix "INC",.unhandled,.raw⟩ := by decide
theorem unknown_catalog_is_not_raw_delivery :
    (evaluate false (request {policy with catalog := none} [.write [10,20] source])).outcome =
      .error .unknownCatalog := by decide
theorem unclassified_extension_is_not_known_unhandled :
    (evaluate false (request {policy with catalog := some []} [.write [10,20] source])).outcome =
      .error .unclassifiedExtension := by decide
theorem unknown_default_is_not_an_explicit_raw_default :
    (evaluate false (request {policy with default := none} [.write [10,20] source])).outcome =
      .error .unknownDefault := by decide
theorem raw_delivery_and_preprocessing_produce_different_actual_results :
    FileInformationRuntime.Event.read 7 ⟨[10,20],source,[777,42]⟩ ∈
      (evaluate false rawRequest).state.files.trace ∧
    FileInformationRuntime.Event.executed 7 [10,20] [42] ∈
      (evaluate false processedRequest).state.files.trace := by decide
theorem deny_default_preserves_the_actual_prior_placement_and_open :
    (evaluate false deniedRequest).outcome = .error .defaultDenied ∧
    (FileInformationRuntime.nodeById (evaluate false deniedRequest).state.files.store 3).toOption =
      some ⟨3,some 1,20,source⟩ ∧
    (evaluate false deniedRequest).state.files.handles = [⟨1,[10,20],3⟩] := by decide
theorem ftp_guard_and_web_guard_are_distinct :
    (evaluate true ftpRequest).outcome = .error .unsafeFtpStorage ∧
    (evaluate true webRequest).outcome = .error .unhandledWebStorage ∧
    (evaluate true processedRequest).outcome = .done := by decide
theorem ftp_only_operation_needs_no_web_catalog_or_default :
    (evaluate true ftpOnlyRequest).outcome = .done ∧
    FileInformationRuntime.Event.read 7 ⟨[11,21],.data [42],[42]⟩ ∈
      (evaluate true ftpOnlyRequest).state.files.trace := by decide
theorem ftp_read_does_not_consult_even_unknown_web_root :
    (evaluate true (request {ftpOnlyPolicy with roots := fun host =>
      match host with | .ftp => some (some [11]) | .web => none}
      [.open .ftp [11,21] 1,.serve .ftp 1 4])).outcome = .done := by decide
theorem private_ftp_storage_is_available_without_exposure :
    (evaluate true privateFtpRequest).outcome = .done ∧
    ¬ SensitiveFileUnderFtpRoot (ftpModel privateFtpRun) () :=
  ⟨by decide,protected_execution_excludes_sensitive_ftp_storage privateFtpRun rfl⟩
theorem execution_budget_failure_retains_prior_real_source_and_handle :
    (evaluate false partialRequest).outcome = .error (.file .executionBudget) ∧
    (FileInformationRuntime.nodeById (evaluate false partialRequest).state.files.store 3).toOption =
      some ⟨3,some 1,20,source⟩ ∧
    (evaluate false partialRequest).state.files.handles = [⟨1,[10,20],3⟩] := by decide

theorem ambiguous_extension_is_not_known_unhandled :
    (evaluate false (request {policy with catalog := some [(.suffix "inc",.unhandled),(.suffix "inc",.unhandled)]}
      [.write [10,20] source])).outcome =
      .error .ambiguousExtension := by decide
theorem duplicate_filename_binding_is_a_retained_error :
    (evaluate false (request {policy with names := [(20,"app.inc"),(20,"app.inc")]}
      [.write [10,20] source])).outcome = .error .ambiguousName := by decide
theorem invalid_filename_and_empty_suffix_are_errors :
    (evaluate false (request {policy with names := [(20,"nested/app.inc")]}
      [.write [10,20] source])).outcome = .error .invalidName ∧
    (evaluate false (request {policy with names := [(20,"app.")]}
      [.write [10,20] source])).outcome = .error .invalidExtension := by decide
theorem actual_absence_of_extension_is_not_unknown_metadata :
    (select {policy with names := [(20,"README")]} 20).toOption =
      some ⟨.absent,.specific .raw,.raw⟩ := by decide
theorem unknown_host_root_is_not_a_disabled_root :
    (evaluate false (request {policy with roots := fun host =>
      match host with | .ftp => none | .web => some (some [10])}
      [.write [11,21] (.data [777])])).outcome = .error (.unknownRoot .ftp) := by decide
theorem actual_outside_ftp_root_cannot_be_served_through_ftp :
    (evaluate false (request policy [.open .ftp [10,20] 1])).outcome = .error (.outsideRoot .ftp) := by decide
theorem actual_denial_is_distinct_from_unknown_service_capabilities :
    (evaluate false (request privateFtpPolicy
      [.write [11,21] (.data [777]),.open .ftp [11,21] 1,.serve .ftp 1 4])).outcome = .error (.file .denied) ∧
    (evaluate false (request {policy with serviceCapabilities := []}
      [.open .ftp [11,21] 1])).outcome = .error (.file .unknownPermission) := by decide

def aliasPolicy : Policy :=
  let files := {policy.files with routes := policy.files.routes ++ [([99],.alias [11,21])]}
  {policy with files := files}
inductive Legal where
  | ftpPublic | ftpPrivate | webProcess | webPhp | webRawCreate
  | outsideStorage | ftpOnly | ftpAlias | emptyFile
  deriving DecidableEq
def legalRequest : Legal → Request
  | .ftpPublic => request policy [.write [11,21] (.data [42]),.open .ftp [11,21] 1,.serve .ftp 1 4]
  | .ftpPrivate => privateFtpRequest
  | .webProcess => processedRequest
  | .webPhp => request policy [.write [10,22] source,.open .web [10,22] 1,.serve .web 1 4]
  | .webRawCreate => request policy [.create [10] 21 9 (.data [42]),.open .web [10,21] 1,.serve .web 1 4]
  | .outsideStorage => request ftpOnlyPolicy [.write [12,21] (.data [777])]
  | .ftpOnly => ftpOnlyRequest
  | .ftpAlias => request aliasPolicy [.write [99] (.data [42]),.open .ftp [99] 1,.serve .ftp 1 4]
  | .emptyFile => request policy [.write [11,21] (.data []),.open .ftp [11,21] 1,.serve .ftp 1 4]
theorem protection_preserves_all_finite_legal_scenarios (scenario : Legal) :
    (evaluate true (legalRequest scenario)).outcome = .done := by cases scenario <;> decide

theorem deny_default_audit_retains_storage_selection_before_failure :
    (summarize (evaluate false deniedRequest)).events =
      [.file (.placed (.blocked .sourceProtected)),
       .stored false true none (some (.unhandled,.denied)),.file .opened,.failed .defaultDenied] := by decide
theorem delivery_failure_keeps_the_entire_previous_audit :
    (execute (evaluate false) deniedRequest [⟨5,⟨.error (.file .unknownActor),[.failed (.file .unknownActor)]⟩⟩]).2 =
      [⟨5,⟨.error (.file .unknownActor),[.failed (.file .unknownActor)]⟩⟩,
       ⟨deniedRequest.occurrence,summarize (evaluate false deniedRequest)⟩] := rfl

end CWE.ServedFileExamples
