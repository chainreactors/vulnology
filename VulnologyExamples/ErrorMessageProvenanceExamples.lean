import Vulnology.Mod.ErrorMessageProvenanceRuntime

namespace CWE.ErrorMessageProvenanceExamples
open ErrorMessageProvenanceRuntime
open ErrorMessageProvenanceRuntime.Content

abbrev existing : File := ⟨600,true⟩
abbrev absent : File := ⟨700,false⟩
abbrev engine : Engine := ⟨800,.append (.literal 20) (.field 0),false⟩
abbrev policy : List (Nat × Bool) := [(10,false),(20,false),(30,false),(700,true),(800,true)]
def environment : Environment := ⟨[(.present,existing),(.missing,absent)],[(.runtime,engine)],some policy,
  some [((1,10),true),((1,20),true),((1,30),true),((1,700),false),((1,800),false)],some [((1,99),true)]⟩
def request (input : Input) : Request := ⟨210,some input,some none,none⟩
abbrev fileRequest : Request := request (.open .missing)
abbrev callRequest : Request := request (.divide .runtime .one .zero)
abbrev verbose : Program := { safe with localScrub := false }
abbrev propagated : Program := { safe with handler := .propagate }
abbrev wrapped : Program := { safe with handler := .wrap,wrapperScrub := false }
abbrev cleanWrapper : Program := { safe with handler := .wrap,wrapperScrub := true }
def output (program : Program) (item : Request := fileRequest) (credits : Option Nat := some 8) : Machine :=
  evaluate program (some environment) item (initial credits)
abbrev fileEvent : Event := .file 0 .missing absent (.missingFile 700)
abbrev callEvent : Event := .call 0 .runtime engine 1 0 .divisionByZero
abbrev productMessage : Message := ⟨0,.error .product [10,700]⟩
abbrev externalMessage : Message := ⟨0,.error .environment [20,800]⟩
abbrev wrapperMessage : Message := ⟨1,.error .product [20,800,30]⟩

abbrev fileKeys : List FileKey := [.present,.missing,.unknown]
abbrev engineKeys : List EngineKey := [.runtime,.unknown]
abbrev arguments : List Argument := [.zero,.one,.two]
def inputs : List Input := fileKeys.map Input.open ++
  engineKeys.flatMap (fun key => arguments.flatMap (fun numerator => arguments.map (Input.divide key numerator))) ++ [.unsupported]
def legal : List Input := [.open .present,.open .missing] ++
  arguments.flatMap (fun numerator => arguments.map (Input.divide .runtime numerator))
theorem full_raw_input_domain_is_complete (input : Input) : input ∈ inputs := by
  cases input with
  | «open» key => cases key <;> decide
  | divide key numerator denominator => cases key <;> cases numerator <;> cases denominator <;> decide
  | unsupported => decide
theorem finite_domain_cardinality : inputs.length = 22 ∧ legal.length = 11 := ⟨rfl,rfl⟩
private theorem legal_public : legal.all (fun input => messagesPublic environment (output safe (request input))) = true := by decide
private theorem legal_progress : legal.all (fun input =>
  let result := output safe (request input)
  result.failure.isNone && result.events.length == 1) = true := by decide
theorem all_legal_operations_complete_without_sensitive_errors (input : Input) (known : input ∈ legal) :
    Safe environment (output safe (request input)) ∧ (output safe (request input)).failure = none ∧
    (output safe (request input)).events.length = 1 := by
  refine ⟨(public_messages_exclude_209_210_211 _ _ (List.all_eq_true.mp legal_public input known)).2,?_⟩
  simpa only [Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] using List.all_eq_true.mp legal_progress input known

theorem every_raw_input_has_explicit_behavior : inputs.all (fun input =>
    let result := output safe (request input)
    match input with
    | .open .unknown => result.failure == some .unknownFile
    | .divide .unknown _ _ => result.failure == some .unknownOrigin
    | .unsupported => result.failure == some .unsupported
    | .open .present | .open .missing | .divide .runtime _ _ => result.failure.isNone) = true := by decide

theorem actual_missing_file_check_creates_210 :
    SelfGeneratedSensitiveError (provenanceModel environment (output verbose)) () := by
  refine ⟨productMessage,700,fileEvent,0,⟨trivial,by decide,by decide,policy,rfl,rfl⟩,
    ⟨.product,[10,700],rfl⟩,⟨by decide,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,by decide,by decide⟩,
    rfl,Or.inl ⟨by decide,by decide⟩⟩

theorem real_external_divide_failure_creates_211 :
    ExternallyGeneratedSensitiveError (provenanceModel environment (output propagated callRequest)) () := by
  refine ⟨externalMessage,800,callEvent,⟨trivial,by decide,by decide,policy,rfl,rfl⟩,
    ⟨.environment,[20,800],rfl⟩,⟨by decide,⟨rfl,rfl⟩⟩,
    ⟨⟨0,.runtime,engine,1,0,rfl,rfl⟩,by decide,by decide⟩,
    0,.runtime,engine,1,rfl,by decide,by decide⟩

theorem self_generation_is_sensitive_without_any_read :
    SelfGeneratedSensitiveError (provenanceModel environment (output verbose)) () ∧
    (output verbose).readings = [(0,.notRequested)] ∧
    ¬ ExposureOfSensitiveInformation (exposureModel environment (output verbose)) () :=
  ⟨actual_missing_file_check_creates_210,rfl,public_readings_exclude_200 _ _ (by decide)⟩

theorem external_generation_is_sensitive_without_any_read :
    ExternallyGeneratedSensitiveError (provenanceModel environment (output propagated callRequest)) () ∧
    (output propagated callRequest).readings = [(0,.notRequested)] ∧
    ¬ ExposureOfSensitiveInformation (exposureModel environment (output propagated callRequest)) () :=
  ⟨real_external_divide_failure_creates_211,rfl,public_readings_exclude_200 _ _ (by decide)⟩

theorem external_raw_and_local_wrapper_have_separate_provenance :
    SelfGeneratedSensitiveError (provenanceModel environment (output wrapped callRequest)) () ∧
    ExternallyGeneratedSensitiveError (provenanceModel environment (output wrapped callRequest)) () ∧
    (output wrapped callRequest).productions = [(.external 0,externalMessage),(.wrapper 0 0,wrapperMessage)] := by
  refine ⟨?_,?_,rfl⟩
  · refine ⟨wrapperMessage,800,callEvent,0,⟨trivial,by decide,by decide,policy,rfl,rfl⟩,
      ⟨.product,[20,800,30],rfl⟩,⟨by decide,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,by decide,by decide⟩,
      rfl,Or.inr (Or.inr ⟨externalMessage,⟨by decide,by decide⟩,by decide,by decide⟩)⟩
  · refine ⟨externalMessage,800,callEvent,⟨trivial,by decide,by decide,policy,rfl,rfl⟩,
      ⟨.environment,[20,800],rfl⟩,⟨by decide,⟨rfl,rfl⟩⟩,
      ⟨⟨0,.runtime,engine,1,0,rfl,rfl⟩,by decide,by decide⟩,
      0,.runtime,engine,1,rfl,by decide,by decide⟩

theorem catch_before_external_renderer_does_not_create_external_error :
    (output safe callRequest).events = [callEvent] ∧
    (output safe callRequest).productions = [(.caught 0,⟨0,.error .product [20]⟩)] ∧
    Safe environment (output safe callRequest) := ⟨rfl,rfl,(public_messages_exclude_209_210_211 _ _ (by decide)).2⟩

theorem scrubbing_wrapper_preserves_original_external_message :
    ExternallyGeneratedSensitiveError (provenanceModel environment (output cleanWrapper callRequest)) () ∧
    (output cleanWrapper callRequest).productions =
      [(.external 0,externalMessage),(.wrapper 0 0,⟨1,.error .product [20,30]⟩)] := by
  refine ⟨?_,rfl⟩
  refine ⟨externalMessage,800,callEvent,⟨trivial,by decide,by decide,policy,rfl,rfl⟩,
    ⟨.environment,[20,800],rfl⟩,⟨by decide,⟨rfl,rfl⟩⟩,
    ⟨⟨0,.runtime,engine,1,0,rfl,rfl⟩,by decide,by decide⟩,
    0,.runtime,engine,1,rfl,by decide,by decide⟩

theorem host_external_formatter_can_scrub_its_own_actual_payload :
    let approved : Environment := { environment with engines := [(.runtime,{ engine with scrub := true })] }
    let result := evaluate propagated (some approved) callRequest (initial (some 8))
    result.productions = [(.external 0,⟨0,.error .environment [20]⟩)] ∧ Safe approved result :=
  ⟨rfl,(public_messages_exclude_209_210_211 _ _ (by decide)).2⟩

theorem successful_real_operations_do_not_generate_diagnostics :
    (output verbose (request (.open .present))).events = [.file 0 .present existing (.value 1)] ∧
    (output propagated (request (.divide .runtime .two .one))).events = [.call 0 .runtime engine 2 1 (.value 2)] ∧
    (output propagated (request (.divide .runtime .one .two))).events = [.call 0 .runtime engine 1 2 (.value 0)] ∧
    (output propagated (request (.divide .runtime .two .one))).productions = [] := ⟨rfl,rfl,rfl,rfl⟩

theorem unknown_or_ambiguous_producer_is_not_defaulted :
    (output propagated (request (.divide .unknown .one .zero))).failure = some .unknownOrigin ∧
    (output propagated (request (.divide .unknown .one .zero))).events = [] ∧
    (output propagated (request (.divide .unknown .one .zero))).productions = [] ∧
    (evaluate propagated (some { environment with engines := [( .runtime,engine),(.runtime,engine)] }) callRequest (initial (some 8))).failure = some .ambiguousOrigin := ⟨rfl,rfl,rfl,rfl⟩

theorem content_admission_error_preserves_actual_error_condition :
    let result := evaluate verbose (some { environment with sensitivity := none }) fileRequest (initial (some 8))
    result.events = [fileEvent] ∧ result.conditions = [0] ∧ result.productions = [] ∧
    result.failure = some (.content .unknownSensitivity) ∧ result.trace.length = 3 := ⟨rfl,rfl,rfl,rfl,rfl⟩

def publicRequest (input : Input := .open .missing) : Request := ⟨210,some input,some (some 1),some 99⟩
theorem actual_output_read_exposes_same_sensitive_information :
    ExposureOfSensitiveInformation (exposureModel environment (output verbose (publicRequest))) () := by
  exact ⟨productMessage,700,1,⟨trivial,by decide,by decide,policy,rfl,rfl⟩,
    ⟨99,[10,700],by decide,by decide⟩,rfl⟩

theorem hiding_after_generation_does_not_erase_210 :
    let hidden := { publicRequest with publication := none }
    SelfGeneratedSensitiveError (provenanceModel environment (output verbose hidden)) () ∧
    (output verbose hidden).readings = [(0,.notPublished)] ∧
    ¬ ExposureOfSensitiveInformation (exposureModel environment (output verbose hidden)) () := by
  refine ⟨?_,rfl,public_readings_exclude_200 _ _ (by decide)⟩
  exact ⟨productMessage,700,fileEvent,0,⟨trivial,by decide,by decide,policy,rfl,rfl⟩,
    ⟨.product,[10,700],rfl⟩,⟨by decide,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,by decide,by decide⟩,
    rfl,Or.inl ⟨by decide,by decide⟩⟩

theorem partial_delivery_keeps_generated_secret_and_actual_public_prefix :
    let result := output verbose (publicRequest) (some 1)
    SelfGeneratedSensitiveError (provenanceModel environment result) () ∧
    result.outputs = [(0,[10])] ∧ result.pending = [700] ∧ result.failure = some .writerFull ∧
    result.readings = [(0,.obtained 99 1 [10])] ∧
    ¬ ExposureOfSensitiveInformation (exposureModel environment result) () := by
  refine ⟨?_,rfl,rfl,rfl,rfl,public_readings_exclude_200 _ _ (by decide)⟩
  exact ⟨productMessage,700,fileEvent,0,⟨trivial,by decide,by decide,policy,rfl,rfl⟩,
    ⟨.product,[10,700],rfl⟩,⟨by decide,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,by decide,by decide⟩,
    rfl,Or.inl ⟨by decide,by decide⟩⟩

theorem unknown_writer_keeps_generated_artifact_and_unwritten_cells :
    (output verbose fileRequest none).productions = [(.checked 0,productMessage)] ∧
    (output verbose fileRequest none).outputs = [(0,[])] ∧
    (output verbose fileRequest none).pending = [10,700] ∧
    (output verbose fileRequest none).failure = some .unknownWriter := ⟨rfl,rfl,rfl,rfl⟩

theorem claimed_origin_does_not_change_actual_factory_provenance :
    let claimed := { output verbose with reportedOrigins := [(0,some .environment)] }
    SelfGeneratedSensitiveError (provenanceModel environment claimed) () := actual_missing_file_check_creates_210

theorem formatter_uses_actual_value_sensitivity :
    InformationExposureRuntime.construct [] (.append (.literal 800) (.literal 30)) = .ok [800,30] ∧
    InformationExposureRuntime.filterContent true [(800,true),(30,false)] = [30] := ⟨rfl,rfl⟩

theorem every_fresh_execution_appends_exact_audit (operation available item state history) (fresh : state.failure = none) :
    execute operation available item state history = (operation available item state,history ++ [⟨item.occurrence,summary (operation available item state)⟩]) := execute_fresh _ _ _ _ _ fresh

theorem first_failure_partial_state_and_history_are_stable (program available requests item state reason history) (failed : state.failure = some reason) :
    evaluate program available item state = state ∧ run (evaluate program) available requests state = state ∧
    execute (evaluate program) available item state history = (state,history) :=
  ⟨evaluate_failed _ _ _ _ _ failed,run_failed _ _ _ _ _ failed,execute_failed _ _ _ _ _ _ failed⟩

def deny : Operation := fun _ _ state => match state.failure with | some _ => state | none => fail state .unsupported
theorem deny_all_cannot_prove_legitimate_availability :
    Safe environment (deny (some environment) fileRequest (initial (some 8))) ∧
    (deny (some environment) fileRequest (initial (some 8))).events = [] ∧ (output safe).events = [fileEvent] :=
  ⟨(public_messages_exclude_209_210_211 _ _ (by decide)).2,rfl,rfl⟩

theorem external_renderer_ignores_product_formatter_options :
    output propagated callRequest = output { propagated with localDetailed := false,localScrub := false,wrapperScrub := false } callRequest := rfl

theorem explicit_unknown_and_equal_duplicate_evidence_are_errors :
    (evaluate safe none fileRequest (initial (some 8))).failure = some .unknownEnvironment ∧
    (output safe { fileRequest with input := none }).failure = some .unknownInput ∧
    (output safe { fileRequest with observer := none }).failure = some (.content .unknownObservation) ∧
    (evaluate safe (some { environment with files := [(.missing,absent),(.missing,absent)] }) fileRequest (initial (some 8))).failure = some .ambiguousFile ∧
    (evaluate safe (some { environment with sensitivity := some (policy ++ [(700,true)]) }) fileRequest (initial (some 8))).failure = some (.content .ambiguousSensitivity) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem later_origin_error_retains_prior_message_output_and_trace :
    let prior := output verbose
    let result := evaluate propagated (some environment) (request (.divide .unknown .one .zero)) prior
    result.events = prior.events ∧ result.productions = prior.productions ∧ result.outputs = prior.outputs ∧
    result.readings = prior.readings ∧ result.failure = some .unknownOrigin ∧
    result.trace = prior.trace ++ [.error .unknownOrigin] := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem secondary_error_is_logged_without_replacing_first_failure :
    let prior := output verbose (publicRequest) (some 1)
    let result := fail prior (.observation .unknownAccess)
    result.failure = some .writerFull ∧ result.productions = prior.productions ∧
    result.outputs = [(0,[10])] ∧ result.pending = [700] ∧
    result.trace = prior.trace ++ [.error (.observation .unknownAccess)] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem both_actual_provenance_branches_refine_sensitive_error_parent :
    SensitiveErrorMessage (insertionModel environment (output verbose)) () ∧
    SensitiveErrorMessage (insertionModel environment (output propagated callRequest)) () :=
  ⟨self_generated_implies_209 actual_missing_file_check_creates_210,
   externally_generated_implies_209 real_external_divide_failure_creates_211⟩

theorem host_policy_is_independent_of_source_cached_sensitivity :
    let rewritten : Environment := { environment with sensitivity := some [(10,false),(700,false)] }
    let result := evaluate verbose (some rewritten) fileRequest (initial (some 8))
    result.productions = [(.checked 0,productMessage)] ∧
    SelfGeneratedSensitiveError (provenanceModel environment result) () :=
  ⟨rfl,actual_missing_file_check_creates_210⟩

theorem partial_external_delivery_keeps_actual_external_generation :
    let result := output propagated callRequest (some 1)
    ExternallyGeneratedSensitiveError (provenanceModel environment result) () ∧
    result.outputs = [(0,[20])] ∧ result.pending = [800] ∧ result.failure = some .writerFull := by
  refine ⟨?_,rfl,rfl,rfl⟩
  refine ⟨externalMessage,800,callEvent,⟨trivial,by decide,by decide,policy,rfl,rfl⟩,
    ⟨.environment,[20,800],rfl⟩,⟨by decide,⟨rfl,rfl⟩⟩,
    ⟨⟨0,.runtime,engine,1,0,rfl,rfl⟩,by decide,by decide⟩,
    0,.runtime,engine,1,rfl,by decide,by decide⟩

end CWE.ErrorMessageProvenanceExamples
