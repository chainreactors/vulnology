import Vulnology.Mod.InformationTransferRuntime

namespace CWE.InformationTransferExamples
open InformationTransferRuntime
open InformationTransferRuntime.Content

private instance {Error Value : Type} [DecidableEq Error] [DecidableEq Value] : DecidableEq (Except Error Value) := fun left right =>
  match left,right with
  | .error first,.error second => if same : first = second then isTrue (by cases same; rfl)
      else isFalse (by intro equal; cases equal; exact same rfl)
  | .ok first,.ok second => if same : first = second then isTrue (by cases same; rfl)
      else isFalse (by intro equal; cases equal; exact same rfl)
  | .error _,.ok _ => isFalse (by intro equal; cases equal)
  | .ok _,.error _ => isFalse (by intro equal; cases equal)
private instance (environment state capture) : Decidable (verifiedCapture environment state capture) := by
  unfold verifiedCapture
  infer_instance
private instance (environment state event) : Decidable (verifiedShare environment state event) := by
  unfold verifiedShare
  infer_instance

abbrev source : Source := ⟨[(0,10),(1,700),(2,20),(3,800)],.append (.field 0) (.field 1),.append (.field 2) (.field 3),.active⟩
abbrev retired : Source := { source with lifecycle := .released }
abbrev archive : Target := ⟨.storage,90⟩
abbrev network : Target := ⟨.transfer,91⟩
abbrev page : Target := ⟨.sharing,92⟩
abbrev targets : List Target := [archive,network,page]
abbrev policy : List (Nat × Bool) := [(10,false),(20,false),(700,true),(800,true)]
def developer : List ((Receiver × Nat) × Bool) := targets.flatMap (fun target => [1,2].flatMap (fun who =>
  [10,20,700,800].map (fun information => ((⟨who,target⟩,information),true))))
def grants : List ((Nat × Nat) × Bool) := [((1,10),true),((1,20),true),((1,700),false),((1,800),false),
  ((2,10),true),((2,20),true),((2,700),true),((2,800),true)]
def access : List ((Nat × Nat) × Bool) := [1,2].flatMap (fun who => [90,91,92].map (fun target => ((who,target),true)))
def environment : Environment := ⟨[(.document,source),(.packet,source),(.retired,retired)],
  [(.archive,archive),(.network,network),(.page,page)],some policy,some developer,some grants,some access⟩
abbrev raw : Program := ⟨.none,.none,true⟩
abbrev htmlOnly : Program := ⟨.all,.none,true⟩
abbrev incomplete : Program := ⟨.body,.body,true⟩
abbrev bypass : Program := ⟨.none,.none,false⟩
def prepareRequest (key : Key := .document) (format : Format := .json) : Request := ⟨212,some (.prepare key format),some false⟩
def shareRequest (target : TargetKey := .network) (audience : Audience := .guest) (read : Bool := false) : Request :=
  ⟨213,some (.share .latest target audience),some read⟩
def workflow (program : Program) (key : Key := .document) (format : Format := .json)
    (target : TargetKey := .network) (audience : Audience := .guest) (read : Bool := false) (credits : Option Nat := some 8) : Machine :=
  run (evaluate program) (some environment) [prepareRequest key format,shareRequest target audience read] (initial credits)
abbrev capture : Capture := ⟨0,.document,source,[10,700,20,800]⟩
abbrev rawSnapshot : Snapshot := ⟨0,0,.json,.message [10,700,20,800]⟩
abbrev partialSnapshot : Snapshot := ⟨0,0,.json,.message [10,20,800]⟩
abbrev rawShare : Share := ⟨0,rawSnapshot,.network,⟨1,network⟩,[(10,true),(700,true),(20,true),(800,true)]⟩
abbrev partialShare : Share := ⟨0,partialSnapshot,.network,⟨1,network⟩,[(10,true),(20,true),(800,true)]⟩
abbrev ownerShare : Share := { rawShare with receiver := ⟨2,network⟩ }

private theorem removalWitness (state : Machine) (snapshot : Snapshot) (event : Share) (information : Nat) (delivered : List Nat)
    (facts : verifiedCapture environment state capture ∧ information ∈ capture.original ∧
      snapshot ∈ state.snapshots ∧ Trace.prepared snapshot ∈ state.trace ∧ information ∈ snapshot.artifact.content ∧
      CheckedInput.lookupUnique InformationExposureRuntime.Failure.unknownSensitivity .ambiguousSensitivity information policy = .ok true ∧
      snapshot.capture = capture.id ∧ verifiedShare environment state event ∧ event.snapshot = snapshot ∧
      accessAuthorization environment event.receiver = some true ∧ (event.id,delivered) ∈ state.outputs ∧ information ∈ delivered ∧
      authorization environment event.receiver.actor information = some false) :
    ImproperRemovalBeforeStorageOrTransfer (removalModel environment state) () := by
  rcases facts with ⟨captured,original,produced,traced,contained,sensitive,sameCapture,shared,sameSnapshot,allowed,written,present,denied⟩
  exact ⟨capture,snapshot,information,event.receiver.target,event.receiver,
    ⟨trivial,⟨produced,traced⟩,contained,policy,rfl,sensitive⟩,⟨captured,original⟩,sameCapture,
    ⟨rfl,event,shared,by rw [sameSnapshot,sameCapture],rfl⟩,
    ⟨rfl,event,delivered,shared,sameSnapshot,rfl,allowed,written,present⟩,denied⟩

private theorem policyWitness (state : Machine) (snapshot : Snapshot) (event : Share) (information : Nat) (delivered : List Nat)
    (facts : snapshot ∈ state.snapshots ∧ Trace.prepared snapshot ∈ state.trace ∧ information ∈ snapshot.artifact.content ∧
      CheckedInput.lookupUnique InformationExposureRuntime.Failure.unknownSensitivity .ambiguousSensitivity information policy = .ok true ∧
      verifiedShare environment state event ∧ event.snapshot = snapshot ∧ (information,true) ∈ event.developer ∧
      developerAuthorization environment event.receiver information = some true ∧
      accessAuthorization environment event.receiver = some true ∧ (event.id,delivered) ∈ state.outputs ∧ information ∈ delivered) :
    ExposureDueToIncompatiblePolicies (policyModel environment state) () := by
  rcases facts with ⟨produced,traced,contained,sensitive,shared,sameSnapshot,intended,developer,allowed,written,present⟩
  exact ⟨snapshot,information,event.receiver,⟨trivial,⟨produced,traced⟩,contained,policy,rfl,sensitive⟩,
    ⟨event,shared,sameSnapshot,rfl,intended⟩,developer,⟨event,delivered,shared,sameSnapshot,rfl,allowed,written,present⟩⟩

abbrev keys : List Key := [.document,.packet,.retired,.unknown]
abbrev formats : List Format := [.html,.json,.unknown]
abbrev references : List Reference := [.latest,.unknown]
abbrev targetKeys : List TargetKey := [.archive,.network,.page,.unknown]
abbrev audiences : List Audience := [.guest,.owner,.unknown]
def inputs : List Input := keys.flatMap (fun key => formats.map (Input.prepare key)) ++
  references.flatMap (fun reference => targetKeys.flatMap (fun target => audiences.map (Input.share reference target))) ++ [.unsupported]
def legal : List (Key × Format × TargetKey × Audience) := [.document,.packet].flatMap (fun key => [.html,.json].flatMap (fun format =>
  [.archive,.network,.page].flatMap (fun target => [.guest,.owner].map (fun audience => (key,format,target,audience)))))
theorem full_raw_input_domain_is_complete (input : Input) : input ∈ inputs := by
  cases input with
  | prepare key format => cases key <;> cases format <;> decide
  | share reference target audience => cases reference <;> cases target <;> cases audience <;> decide
  | unsupported => decide
theorem finite_domain_cardinality : inputs.length = 37 ∧ legal.length = 24 := ⟨rfl,rfl⟩
private theorem legal_public : legal.all (fun args => outputsPublic environment (workflow safe args.1 args.2.1 args.2.2.1 args.2.2.2)) = true := by decide
private theorem legal_progress : legal.all (fun args =>
  let result := workflow safe args.1 args.2.1 args.2.2.1 args.2.2.2
  result.failure.isNone && result.captures.length == 1 && result.snapshots.length == 1 &&
  result.shares.length == 1 && (result.outputs.flatMap Prod.snd).length == 2) = true := by decide
theorem all_legal_workflows_clean_and_genuinely_share (args : Key × Format × TargetKey × Audience) (known : args ∈ legal) :
    let result := workflow safe args.1 args.2.1 args.2.2.1 args.2.2.2
    Safe environment result ∧ ¬ SensitiveInformationInSentData (sentModel environment result) () ∧
    result.failure = none ∧ result.captures.length = 1 ∧ result.snapshots.length = 1 ∧
    result.shares.length = 1 ∧ (result.outputs.flatMap Prod.snd).length = 2 := by
  refine ⟨public_outputs_exclude_212_213 _ _ (List.all_eq_true.mp legal_public args known),
    public_outputs_exclude_201 _ _ (List.all_eq_true.mp legal_public args known),?_⟩
  simpa only [Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,and_assoc] using List.all_eq_true.mp legal_progress args known

theorem actual_unremoved_active_resource_is_212 :
    ImproperRemovalBeforeStorageOrTransfer (removalModel environment (workflow raw)) () :=
  removalWitness _ rawSnapshot rawShare 700 [10,700,20,800] (by decide)
theorem intended_developer_disclosure_of_stakeholder_sensitive_data_is_213 :
    ExposureDueToIncompatiblePolicies (policyModel environment (workflow raw)) () :=
  policyWitness _ rawSnapshot rawShare 700 [10,700,20,800] (by decide)
theorem available_without_read_still_establishes_212_and_213 :
    ImproperRemovalBeforeStorageOrTransfer (removalModel environment (workflow raw)) () ∧
    ExposureDueToIncompatiblePolicies (policyModel environment (workflow raw)) () ∧
    (workflow raw).readings = [(0,.notRequested)] ∧
    ¬ ExposureOfSensitiveInformation (exposureModel environment (workflow raw)) () :=
  ⟨actual_unremoved_active_resource_is_212,intended_developer_disclosure_of_stakeholder_sensitive_data_is_213,
    rfl,public_readings_exclude_200 _ _ (by decide)⟩
theorem actual_read_of_same_retained_information_is_200 :
    ExposureOfSensitiveInformation (exposureModel environment (workflow raw .document .json .network .guest true)) () := by
  exact ⟨rawSnapshot,700,⟨1,network⟩,⟨trivial,⟨by decide,by decide⟩,by decide,policy,rfl,rfl⟩,
    ⟨rawShare,91,[10,700,20,800],⟨by decide,by decide,by decide,by decide,rfl⟩,rfl,rfl,by decide,by decide⟩,rfl⟩
theorem cleaning_body_only_leaves_actual_sensitive_metadata :
    (workflow incomplete).snapshots = [partialSnapshot] ∧
    700 ∉ partialSnapshot.artifact.content ∧ 800 ∈ partialSnapshot.artifact.content ∧
    ImproperRemovalBeforeStorageOrTransfer (removalModel environment (workflow incomplete)) () :=
  ⟨rfl,by decide,by decide,removalWitness _ partialSnapshot partialShare 800 [10,20,800] (by decide)⟩
theorem format_branch_must_clean_json_as_well_as_html :
    (workflow htmlOnly .document .html).snapshots = [⟨0,0,.html,.message [10,20]⟩] ∧
    Safe environment (workflow htmlOnly .document .html) ∧
    ImproperRemovalBeforeStorageOrTransfer (removalModel environment (workflow htmlOnly)) () :=
  ⟨rfl,public_outputs_exclude_212_213 _ _ (by decide),actual_unremoved_active_resource_is_212⟩
theorem prepared_sensitive_resource_without_sharing_is_not_212_or_213 :
    let result := evaluate raw (some environment) (prepareRequest) (initial (some 8))
    result.captures = [capture] ∧ result.snapshots = [rawSnapshot] ∧ result.shares = [] ∧ Safe environment result :=
  ⟨rfl,rfl,rfl,public_outputs_exclude_212_213 _ _ (by decide)⟩
theorem released_for_reuse_is_an_explicit_separate_lifecycle :
    let result := evaluate raw (some environment) (prepareRequest .retired) (initial (some 8))
    result.failure = some .releasedResource ∧ result.captures = [] ∧ result.snapshots = [] ∧ Safe environment result :=
  ⟨rfl,rfl,rfl,public_outputs_exclude_212_213 _ _ (by decide)⟩
theorem stakeholder_sensitive_and_actor_authorized_are_independent :
    ExposureDueToIncompatiblePolicies (policyModel environment (workflow raw .document .json .network .owner true)) () ∧
    authorization environment 2 700 = some true ∧
    ¬ ExposureOfSensitiveInformation (exposureModel environment (workflow raw .document .json .network .owner true)) () :=
  ⟨policyWitness _ rawSnapshot ownerShare 700 [10,700,20,800] (by decide),rfl,authorized_readings_exclude_200 _ _ (by decide)⟩
theorem sensitivity_is_by_actual_value_even_in_literal_content :
    InformationExposureRuntime.construct [] (.append (.literal 700) (.literal 10)) = .ok [700,10] ∧
    InformationExposureRuntime.filterContent true [(700,true),(10,false)] = [10] := ⟨rfl,rfl⟩

def rejecting : Environment := { environment with developer := some (developer.map (fun entry => (entry.1,false))) }
def rejectingOutput (program : Program) : Machine := run (evaluate program) (some rejecting) [prepareRequest,shareRequest] (initial (some 8))
theorem developer_denial_is_explicit_and_preserves_prepared_resource :
    (rejectingOutput raw).failure = some .developerDenied ∧ (rejectingOutput raw).snapshots = [rawSnapshot] ∧
    (rejectingOutput raw).shares = [] ∧ (rejectingOutput raw).outputs = [] := ⟨rfl,rfl,rfl,rfl⟩
theorem bypassing_developer_denial_is_not_developer_intended_213 :
    (rejectingOutput bypass).outputs = [(0,[10,700,20,800])] ∧
    ¬ ExposureDueToIncompatiblePolicies (policyModel rejecting (rejectingOutput bypass)) () :=
  ⟨rfl,rejecting_developer_evidence_excludes_213 _ _ (by decide)⟩

theorem unknown_policies_never_default_to_public_or_permission :
    (evaluate safe (some { environment with sensitivity := none }) (prepareRequest) (initial (some 8))).failure = some (.body .unknownSensitivity) ∧
    (share raw { environment with developer := none } shareRequest .latest .network .guest (evaluate raw (some environment) prepareRequest (initial (some 8)))).failure = some .unknownDeveloperPolicy ∧
    (share raw { environment with authorization := none } shareRequest .latest .network .guest (evaluate raw (some environment) prepareRequest (initial (some 8)))).failure = some .unknownAuthorization ∧
    (share raw { environment with access := none } shareRequest .latest .network .guest (evaluate raw (some environment) prepareRequest (initial (some 8)))).failure = some .unknownAccess := ⟨rfl,rfl,rfl,rfl⟩
theorem equal_valued_duplicate_policies_are_errors :
    (evaluate safe (some { environment with sources := [(.document,source),(.document,source)] }) prepareRequest (initial (some 8))).failure = some .ambiguousSource ∧
    (evaluate safe (some { environment with sensitivity := some (policy ++ [(700,true)]) }) prepareRequest (initial (some 8))).failure = some (.body .ambiguousSensitivity) ∧
    (share raw { environment with developer := some (developer ++ [((⟨1,network⟩,700),true)]) } shareRequest .latest .network .guest (evaluate raw (some environment) prepareRequest (initial (some 8)))).failure = some .ambiguousDeveloperDecision := ⟨rfl,rfl,rfl⟩
theorem unknown_prepared_target_actor_and_observation_are_errors :
    (evaluate raw (some environment) shareRequest (initial (some 8))).failure = some .unknownPrepared ∧
    (share raw environment shareRequest .unknown .network .guest (workflow raw)).failure = some .unknownPrepared ∧
    (share raw environment shareRequest .latest .unknown .guest (workflow raw)).failure = some .unknownTarget ∧
    (share raw environment shareRequest .latest .network .unknown (workflow raw)).failure = some .unknownActor ∧
    (share raw environment { shareRequest with observation := none } .latest .network .guest (workflow raw)).failure = some .unknownObservation := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem partial_public_prefix_retains_sensitive_snapshot_without_disclosure :
    let result := workflow raw .document .json .network .guest true (some 1)
    result.snapshots = [rawSnapshot] ∧ result.outputs = [(0,[10])] ∧ result.pending = [700,20,800] ∧
    result.failure = some .writerFull ∧ result.readings = [(0,.obtained 91 1 [10])] ∧
    Safe environment result ∧ ¬ ExposureOfSensitiveInformation (exposureModel environment result) () :=
  ⟨rfl,rfl,rfl,rfl,rfl,public_outputs_exclude_212_213 _ _ (by decide),public_readings_exclude_200 _ _ (by decide)⟩
theorem partial_secret_prefix_is_already_available_before_writer_failure :
    let result := workflow raw .document .json .network .guest true (some 2)
    result.outputs = [(0,[10,700])] ∧ result.pending = [20,800] ∧ result.failure = some .writerFull ∧
    ImproperRemovalBeforeStorageOrTransfer (removalModel environment result) () ∧
    ExposureDueToIncompatiblePolicies (policyModel environment result) () :=
  ⟨rfl,rfl,rfl,removalWitness _ rawSnapshot rawShare 700 [10,700] (by decide),policyWitness _ rawSnapshot rawShare 700 [10,700] (by decide)⟩
theorem unknown_writer_keeps_complete_prepared_resource_and_pending_content :
    let result := workflow raw .document .json .network .guest false none
    result.captures = [capture] ∧ result.snapshots = [rawSnapshot] ∧ result.outputs = [(0,[])] ∧
    result.pending = [10,700,20,800] ∧ result.failure = some .unknownWriter ∧ Safe environment result :=
  ⟨rfl,rfl,rfl,rfl,rfl,public_outputs_exclude_212_213 _ _ (by decide)⟩
theorem later_error_retains_prior_snapshots_actual_outputs_and_trace :
    let prior := workflow raw
    let item : Request := ⟨999,some (.prepare .unknown .json),some false⟩
    let result := evaluate safe (some environment) item prior
    result.captures = prior.captures ∧ result.snapshots = prior.snapshots ∧ result.outputs = prior.outputs ∧
    result.failure = some .unknownSource ∧ result.trace = prior.trace ++ [.attempt 999 item.input,.error .unknownSource] := ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem every_fresh_execution_appends_exact_audit (operation available item state history) (fresh : state.failure = none) :
    execute operation available item state history = (operation available item state,history ++ [⟨item.occurrence,summary (operation available item state)⟩]) := execute_fresh _ _ _ _ _ fresh
theorem first_failure_partial_state_and_history_are_stable (program available requests item state reason history) (failed : state.failure = some reason) :
    evaluate program available item state = state ∧ run (evaluate program) available requests state = state ∧
    execute (evaluate program) available item state history = (state,history) :=
  ⟨evaluate_failed _ _ _ _ _ failed,run_failed _ _ _ _ _ failed,execute_failed _ _ _ _ _ _ failed⟩
theorem claimed_clean_flag_cannot_remove_actual_secret :
    let claimed := { workflow raw with reportedClean := [(0,true)] }
    ImproperRemovalBeforeStorageOrTransfer (removalModel environment claimed) () := actual_unremoved_active_resource_is_212
theorem source_rewritten_policy_cannot_change_original_host_sensitivity :
    let rewritten : Environment := { environment with sensitivity := some [(10,false),(20,false),(700,false),(800,false)] }
    let result := run (evaluate safe) (some rewritten) [prepareRequest,shareRequest] (initial (some 8))
    result = workflow raw ∧ ImproperRemovalBeforeStorageOrTransfer (removalModel environment result) () :=
  ⟨rfl,actual_unremoved_active_resource_is_212⟩
theorem unknown_metadata_sensitivity_keeps_actual_original_capture :
    let result := evaluate safe (some { environment with sensitivity := some [(10,false),(700,true)] }) prepareRequest (initial (some 8))
    result.captures = [capture] ∧ result.snapshots = [] ∧ result.failure = some (.metadata .unknownSensitivity) ∧
    result.trace = [.attempt 212 prepareRequest.input,.captured capture,.error (.metadata .unknownSensitivity)] := ⟨rfl,rfl,rfl,rfl⟩
theorem secondary_error_is_logged_without_replacing_first_failure :
    let prior := workflow raw .document .json .network .guest true (some 1)
    let result := fail prior .unknownAccess
    result.failure = some .writerFull ∧ result.outputs = prior.outputs ∧ result.pending = prior.pending ∧
    result.trace = prior.trace ++ [.error .unknownAccess] := ⟨rfl,rfl,rfl,rfl⟩
def deniedEnvironment : Environment := { environment with access := some (access.map (fun entry => (entry.1,false))) }
theorem stored_sensitive_content_without_target_access_is_not_available :
    let result := run (evaluate raw) (some deniedEnvironment) [prepareRequest,shareRequest .archive .guest true] (initial (some 8))
    result.outputs = [(0,[10,700,20,800])] ∧ result.readings = [(0,.denied)] ∧ Safe deniedEnvironment result ∧
    ¬ ExposureOfSensitiveInformation (exposureModel deniedEnvironment result) () :=
  ⟨rfl,rfl,denied_shares_exclude_212_213 _ _ (by decide),public_readings_exclude_200 _ _ (by decide)⟩
def deny : Operation := fun _ _ state => match state.failure with | some _ => state | none => fail state .unsupported
theorem deny_all_cannot_prove_legitimate_sharing :
    Safe environment (run deny (some environment) [prepareRequest,shareRequest] (initial (some 8))) ∧
    (run deny (some environment) [prepareRequest,shareRequest] (initial (some 8))).outputs = [] ∧
    (workflow safe).outputs = [(0,[10,20])] :=
  ⟨public_outputs_exclude_212_213 _ _ (by decide),rfl,rfl⟩
theorem explicit_unknown_environment_and_input_are_errors :
    (evaluate safe none prepareRequest (initial (some 8))).failure = some .unknownEnvironment ∧
    (evaluate safe (some environment) { prepareRequest with input := none } (initial (some 8))).failure = some .unknownInput := ⟨rfl,rfl⟩

theorem every_raw_input_has_explicit_phase_behavior : inputs.all (fun input =>
    let before := match input with
      | .share _ _ _ => evaluate safe (some environment) prepareRequest (initial (some 8))
      | _ => initial (some 8)
    let result := evaluate safe (some environment) ⟨214,some input,some false⟩ before
    match input with
    | .prepare .unknown _ => result.failure == some .unknownSource
    | .prepare .retired _ => result.failure == some .releasedResource
    | .prepare _ .unknown => result.failure == some .unknownFormat
    | .share .unknown _ _ => result.failure == some .unknownPrepared
    | .share .latest .unknown _ => result.failure == some .unknownTarget
    | .share .latest _ .unknown => result.failure == some .unknownActor
    | .unsupported => result.failure == some .unsupported
    | .prepare .document .html | .prepare .document .json | .prepare .packet .html | .prepare .packet .json |
      .share .latest .archive .guest | .share .latest .archive .owner |
      .share .latest .network .guest | .share .latest .network .owner |
      .share .latest .page .guest | .share .latest .page .owner => result.failure.isNone) = true := by decide

private theorem sentWitness (state : Machine) (information : Nat) (delivered : List Nat)
    (facts : verifiedShare environment state rawShare ∧ (rawShare.id,delivered) ∈ state.outputs ∧ information ∈ delivered ∧
      CheckedInput.lookupUnique InformationExposureRuntime.Failure.unknownSensitivity .ambiguousSensitivity information policy = .ok true ∧
      authorization environment rawShare.receiver.actor information = some false) :
    SensitiveInformationInSentData (sentModel environment state) () := by
  rcases facts with ⟨shared,written,present,sensitive,denied⟩
  exact ⟨(rawShare,delivered),information,rawShare.receiver,
    ⟨trivial,⟨shared,rfl,written⟩,present,policy,rfl,sensitive⟩,⟨rfl,rfl⟩,denied⟩

theorem actual_delivered_sensitive_prefix_is_201_without_read :
    SensitiveInformationInSentData (sentModel environment (workflow raw)) () ∧
    (workflow raw).readings = [(0,.notRequested)] :=
  ⟨sentWitness _ 700 [10,700,20,800] (by decide),rfl⟩
theorem public_delivered_prefix_before_secret_is_not_201 :
    let result := workflow raw .document .json .network .guest false (some 1)
    result.snapshots = [rawSnapshot] ∧ result.outputs = [(0,[10])] ∧ result.pending = [700,20,800] ∧
    ¬ SensitiveInformationInSentData (sentModel environment result) () :=
  ⟨rfl,rfl,rfl,public_outputs_exclude_201 _ _ (by decide)⟩
theorem partial_sensitive_delivery_already_establishes_201 :
    let result := workflow raw .document .json .network .guest false (some 2)
    result.outputs = [(0,[10,700])] ∧ result.pending = [20,800] ∧ result.failure = some .writerFull ∧
    SensitiveInformationInSentData (sentModel environment result) () :=
  ⟨rfl,rfl,rfl,sentWitness _ 700 [10,700] (by decide)⟩
theorem actual_storage_and_page_sharing_are_not_transmission :
    (workflow raw .document .json .archive).outputs = [(0,[10,700,20,800])] ∧
    (workflow raw .document .json .page).outputs = [(0,[10,700,20,800])] ∧
    ¬ SensitiveInformationInSentData (sentModel environment (workflow raw .document .json .archive)) () ∧
    ¬ SensitiveInformationInSentData (sentModel environment (workflow raw .document .json .page)) () :=
  ⟨rfl,rfl,no_transfer_shares_exclude_201 _ _ (by decide),no_transfer_shares_exclude_201 _ _ (by decide)⟩
theorem active_storage_and_sharing_can_still_have_improper_removal :
    ImproperRemovalBeforeStorageOrTransfer (removalModel environment (workflow raw .document .json .archive)) () ∧
    ImproperRemovalBeforeStorageOrTransfer (removalModel environment (workflow raw .document .json .page)) () :=
  ⟨removalWitness _ rawSnapshot { rawShare with targetKey := .archive,receiver := ⟨1,archive⟩ } 700 [10,700,20,800] (by decide),
   removalWitness _ rawSnapshot { rawShare with targetKey := .page,receiver := ⟨1,page⟩ } 700 [10,700,20,800] (by decide)⟩
theorem reachable_recipient_is_independent_of_information_authorization :
    accessAuthorization environment ⟨1,network⟩ = some true ∧ authorization environment 1 700 = some false ∧
    SensitiveInformationInSentData (sentModel environment (workflow raw)) () :=
  ⟨rfl,rfl,actual_delivered_sensitive_prefix_is_201_without_read.1⟩
theorem authorized_recipient_can_receive_sensitive_data_without_201 :
    (workflow raw .document .json .network .owner).outputs = [(0,[10,700,20,800])] ∧
    ¬ SensitiveInformationInSentData (sentModel environment (workflow raw .document .json .network .owner)) () :=
  ⟨rfl,authorized_sent_prefixes_exclude_201 _ _ (by decide)⟩
theorem refused_network_route_keeps_prepared_state_without_delivery :
    let result := run (evaluate raw) (some deniedEnvironment) [prepareRequest,shareRequest] (initial (some 8))
    result.snapshots = [rawSnapshot] ∧ result.shares = [] ∧ result.outputs = [] ∧ result.failure = some .recipientUnavailable ∧
    ¬ SensitiveInformationInSentData (sentModel deniedEnvironment result) () :=
  ⟨rfl,rfl,rfl,rfl,public_outputs_exclude_201 _ _ (by decide)⟩
theorem unknown_or_ambiguous_route_never_delivers :
    let prepared := evaluate raw (some environment) prepareRequest (initial (some 8))
    let missing := share raw { environment with access := some [] } shareRequest .latest .network .guest prepared
    let duplicate := share raw { environment with access := some (access ++ [((1,91),true)]) } shareRequest .latest .network .guest prepared
    missing.failure = some .unknownAccessDecision ∧ missing.snapshots = [rawSnapshot] ∧ missing.outputs = [] ∧
    duplicate.failure = some .ambiguousAccessDecision ∧ duplicate.snapshots = [rawSnapshot] ∧ duplicate.outputs = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem audit_keeps_every_ordered_redacted_event_and_secondary_error :
    let result := fail (workflow raw .document .json .network .guest true (some 1)) .unknownAccess
    let expected : List SummaryEvent := [.attempt,.captured 4,.prepared 4,.attempt,.shared .transfer 4,
      .written,.error .writerFull,.observed (.obtained 1),.error .unknownAccess]
    (summary result).trace = expected ∧
    (execute (fun _ _ _ => result) (some environment) shareRequest (initial (some 8)) []).2 =
      [⟨213,⟨1,1,1,1,3,some .writerFull,expected⟩⟩] := ⟨rfl,rfl⟩

end CWE.InformationTransferExamples
