import Vulnology.Mod.ErrorHandlingPolicyRuntime

namespace CWE.ErrorHandlingPolicyExamples
open ErrorHandlingPolicyRuntime

private instance exceptDecidableEq [DecidableEq E] [DecidableEq A] : DecidableEq (Except E A)
  | .error left,.error right => if h : left = right then isTrue (by cases h; rfl) else isFalse (by intro same; cases same; exact h rfl)
  | .ok left,.ok right => if h : left = right then isTrue (by cases h; rfl) else isFalse (by intro same; cases same; exact h rfl)
  | .error _,.ok _ => isFalse (by intro same; cases same)
  | .ok _,.error _ => isFalse (by intro same; cases same)

def httpFatal : Body := [.log (.literal 4),.status 500,.page,.finish]
def httpWarning : Body := [.log (.literal 4),.status 404,.page,.finish]
def libraryFailure : Body := [.log (.literal 4),.value 1,.finish]
def logOnly : Body := [.log (.literal 4),.finish]
def code : Code := ⟨[
  ((.calculation,.http),.invoke 0),((.calculation,.library),.invoke 2),
  ((.document,.http),.invoke 1),((.document,.library),.invoke 3)],
  [(0,httpFatal),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)]⟩
def badCode : Code := { code with definitions := [(0,logOnly),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] }
def strategy : Strategy := ⟨0,[
  ((.fatal,.http),[httpFatal]),((.recoverable,.http),[httpWarning]),
  ((.fatal,.library),[libraryFailure]),((.recoverable,.library),[libraryFailure])]⟩
def allCustom : J2EEConfig := ⟨[],[],some .ordinary⟩
def noCustom : J2EEConfig := ⟨[],[],none⟩
def partialPages : J2EEConfig := ⟨[(404,.ordinary)],[],none⟩
def environment : Environment := {
  files := [(.present,⟨20,true⟩),(.missing,⟨21,false⟩)]
  strategies := some [strategy]
  severity := some [(.calculation,.fatal),(.document,.recoverable)]
  configuration := some (.j2ee allCustom)
  pages := [(.ordinary,⟨.literal 3,[]⟩),(.sensitive,⟨.append (.literal 3) (.literal 7),[]⟩)]
  framework := some ⟨⟨.append (.literal 2) (.literal 7),[]⟩,⟨.literal 2,[]⟩⟩
  initialStatus := some 200
  statusMeaning := some [(200,false),(404,true),(500,true)]
  valueMeaning := some [(0,false),(1,true)]
  access := some [((1,0),true)] }
def request (input : Input) : Request := ⟨1,some input,some none,none⟩
def failureInput (protocol : Protocol := .http) (audience : Audience := .remote) : Input := .invoke (.divide .one .zero) protocol audience
def workflow (source : Code := code) (host : Environment := environment) (inputs : List Input := [failureInput]) (credits : Option Nat := some 30) : Machine :=
  run (evaluate source) (some host) (inputs.map request) (initial credits)
def execution (protocol : Protocol := .http) (audience : Audience := .remote) : Execution :=
  ⟨0,.divide .one .zero,protocol,audience,none,.divisionByZero⟩
def loggedSuccess : Response := ⟨execution,⟨some 200,none⟩,none,[]⟩
def returnedFailure : Response := ⟨execution .library,⟨none,some 1⟩,none,[]⟩
def pageResponse (factory : Factory) (content : List Nat) (audience : Audience := .remote) : Response :=
  ⟨execution .http audience,⟨some 500,none⟩,some ⟨0,factory,.error (match factory with | .developer _ => .product | _ => .environment) content⟩,content⟩
def noPageReport : ConfigurationReport := ⟨.j2ee noCustom,[]⟩
def partialReport : ConfigurationReport := ⟨.j2ee partialPages,[.ordinary]⟩
def partialCoverage : CoverageReport := ⟨partialReport,[.runtime,.notFound],[(.runtime,false),(.notFound,true)]⟩
def aspReport (mode : Mode) : ConfigurationReport := ⟨.aspNet mode none,[]⟩

def badReport : CodeReport := ⟨badCode,[
  ⟨.calculation,.http,.fatal,logOnly⟩,⟨.calculation,.library,.fatal,libraryFailure⟩,
  ⟨.document,.http,.recoverable,httpWarning⟩,⟨.document,.library,.recoverable,libraryFailure⟩],[strategy],[(0,false)]⟩
def goodReport : CodeReport := ⟨code,[
  ⟨.calculation,.http,.fatal,httpFatal⟩,⟨.calculation,.library,.fatal,libraryFailure⟩,
  ⟨.document,.http,.recoverable,httpWarning⟩,⟨.document,.library,.recoverable,libraryFailure⟩],[strategy],[(0,true)]⟩

def captured (source : Code := code) (host : Environment := environment) (inputs : List Input := [failureInput]) (credits : Option Nat := some 30) : ActualRun :=
  capture credits [] (inputs.map fun input => ⟨source,some host,request input⟩)

private instance executionDecidable (environment state execution) : Decidable (verifiedExecution environment state execution) := by unfold verifiedExecution; infer_instance
private instance generatedDecidable (environment state response generated) : Decidable (verifiedGenerated environment state response generated) := by unfold verifiedGenerated; infer_instance
private instance responseDecidable (code environment state response) : Decidable (verifiedResponse code environment state response) := by
  unfold verifiedResponse
  split <;> cases response.page <;> infer_instance
private instance codeReportDecidable (code environment state report) : Decidable (verifiedCodeReport code environment state report) := by unfold verifiedCodeReport; infer_instance
private instance configurationReportDecidable (environment state report) : Decidable (verifiedConfigurationReport environment state report) := by unfold verifiedConfigurationReport; infer_instance
private instance coverageReportDecidable (environment state report) : Decidable (verifiedCoverageReport environment state report) := by unfold verifiedCoverageReport; infer_instance
private instance frameDecidable (execution : ActualRun) (occurrence : Nat) (predicate : Frame → Environment → Prop)
    [each : ∀ frame environment, Decidable (predicate frame environment)] : Decidable (atFrame execution occurrence predicate) := by
  unfold atFrame
  split
  · infer_instance
  · split <;> infer_instance
private instance producedExecutionDecidable (run occurrence event) : Decidable (producedExecution run occurrence event) := by unfold producedExecution; infer_instance
private instance producedResponseDecidable (run occurrence response) : Decidable (producedResponse run occurrence response) := by unfold producedResponse; infer_instance
private instance producedCodeDecidable (run observation) : Decidable (producedCodeReport run observation) := by unfold producedCodeReport; infer_instance
private instance producedConfigurationDecidable (run observation) : Decidable (producedConfigurationReport run observation) := by unfold producedConfigurationReport; infer_instance
private instance producedCoverageDecidable (run observation) : Decidable (producedCoverageReport run observation) := by unfold producedCoverageReport; infer_instance

theorem actual_log_only_catch_returns_known_200_without_failure_signal :
    MissingReportOfErrorCondition (producerModel (captured badCode)) 0 := by
  refine ⟨?_,execution,(0,loggedSuccess),?_,rfl,?_,rfl⟩
  · change atFrame (captured badCode) 0 (fun _ _ => True)
    decide
  · change producedExecution (captured badCode) 0 execution
    decide
  · change 0 = 0 ∧ loggedSuccess.execution = execution ∧ producedResponse (captured badCode) 0 loggedSuccess
    exact ⟨rfl,rfl,by decide⟩

theorem real_library_return_requires_no_http_status_or_consumer :
    (workflow code environment [failureInput .library]).responses = [returnedFailure] ∧
    (signal environment returnedFailure.envelope) = .ok true ∧
    (workflow code environment [failureInput .library]).outputs = [] := by decide

theorem code_wide_standardization_is_checked_without_error_request :
    MissingStandardizedErrorHandling (standardModel (captured badCode environment [.inspectCode])) (0,badReport) ∧
    (workflow badCode environment [.inspectCode]).executions = [] := by
  exact ⟨nonstandard_inspection _ _ (by decide) (by decide) (by decide),by decide⟩

theorem different_severity_methods_share_a_real_standard :
    inspectCode code environment = .ok goodReport ∧ standardized goodReport = true ∧ httpFatal ≠ httpWarning := by decide

theorem j2ee_without_any_mapping_is_configuration_evidence_without_request :
    J2EEMissingCustomErrorPage
      (j2eeModel (captured code { environment with configuration := some (.j2ee noCustom) } [.inspectConfiguration])) (0,noPageReport) := by
  refine ⟨?_,⟨noCustom,rfl⟩,?_,?_⟩
  · change producedConfigurationReport (captured code { environment with configuration := some (.j2ee noCustom) } [.inspectConfiguration]) (0,noPageReport)
    decide
  · change producedConfigurationReport (captured code { environment with configuration := some (.j2ee noCustom) } [.inspectConfiguration]) (0,noPageReport)
    decide
  · rintro ⟨page,contained⟩
    exact List.not_mem_nil contained

theorem partial_404_configuration_has_an_uncovered_actual_possible_case :
    J2EEUncoveredErrorCase
      (j2eeCoverageModel (captured code { environment with configuration := some (.j2ee partialPages) } [.inspectCoverage])) (0,partialCoverage) := by
  refine ⟨?_,⟨partialPages,rfl⟩,?_,.runtime,?_,?_⟩
  · change producedCoverageReport (captured code { environment with configuration := some (.j2ee partialPages) } [.inspectCoverage]) (0,partialCoverage)
    decide
  · change producedCoverageReport (captured code { environment with configuration := some (.j2ee partialPages) } [.inspectCoverage]) (0,partialCoverage)
    decide
  · change ErrorCase.runtime ∈ partialCoverage.possible
    decide
  · rfl

theorem partial_configuration_is_not_literal_absence_of_all_pages :
    ¬ J2EEMissingCustomErrorPage
      (j2eeModel (captured code { environment with configuration := some (.j2ee partialPages) } [.inspectConfiguration])) (0,partialReport) := by
  rintro ⟨_,_,_,missing⟩
  exact missing ⟨.ordinary,by decide⟩

theorem actual_uncovered_500_returns_noncustom_without_actual_user_read :
    MissingCustomErrorPage (pageModel (captured code { environment with configuration := some (.j2ee partialPages) })) 0 := by
  refine ⟨?_,execution,(0,pageResponse .frameworkDetailed [2,7]),.remote,?_,?_,rfl⟩
  · change atFrame (captured code { environment with configuration := some (.j2ee partialPages) }) 0 (fun _ _ => True)
    decide
  · change producedExecution _ 0 execution ∧ (errorCase execution.result).isSome = true
    exact ⟨by decide,rfl⟩
  · change 0 = 0 ∧ _ ∧ _ ∧ _ ∧ producedResponse _ 0 _
    exact ⟨rfl,rfl,rfl,rfl,by decide⟩

theorem remote_only_without_redirect_selects_restricted_custom_error_behavior :
    (workflow code { environment with configuration := some (.aspNet .remoteOnly none) }).responses = [pageResponse .frameworkRestricted [2]] ∧
    (workflow code { environment with configuration := some (.aspNet .remoteOnly none) }).readings = [(0,.notRequested)] ∧
    enabled .remoteOnly .remote = true ∧ customized .frameworkRestricted = true := by decide

theorem remote_only_local_detail_does_not_disable_remote_policy :
    (workflow code { environment with configuration := some (.aspNet .remoteOnly none) } [failureInput .http .onsite]).responses =
      [pageResponse .frameworkDetailed [2,7] .onsite] ∧
    enabled .remoteOnly .remote = true ∧ enabled .remoteOnly .onsite = false := by decide

/-- Configuration probes consume only their configuration evidence. -/
def configurationOnly (configuration : Configuration) : Environment := {
  files := [],strategies := none,severity := none,configuration := some configuration,
  pages := [],framework := none,initialStatus := none,statusMeaning := none,valueMeaning := none,
  access := none }

def repaired : ActualRun := capture (some 30) [] [
  ⟨badCode,some { environment with configuration := some (.j2ee noCustom) },request failureInput⟩,
  ⟨badCode,some environment,request .inspectCode⟩,
  ⟨code,some environment,request failureInput⟩,
  ⟨code,some environment,request .inspectCode⟩]

def repairedConfiguration : ActualRun := capture (some 30) [] [
  ⟨code,some { environment with configuration := some (.j2ee noCustom) },request failureInput⟩,
  ⟨code,some environment,request failureInput⟩]

def unknownMeaning : Environment := { environment with statusMeaning := none }

def repairedMeaning : ActualRun := capture (some 30) [] [
  ⟨badCode,some environment,request failureInput⟩,
  ⟨badCode,some unknownMeaning,request .inspectConfiguration⟩]

theorem later_handler_repair_preserves_the_actual_392_occurrence :
    MissingReportOfErrorCondition (producerModel repaired) 0 := by
  refine ⟨?_,execution,(0,loggedSuccess),?_,rfl,?_,rfl⟩
  · change atFrame repaired 0 (fun _ _ => True)
    decide
  · change producedExecution repaired 0 execution
    decide
  · change 0 = 0 ∧ loggedSuccess.execution = execution ∧ producedResponse repaired 0 loggedSuccess
    exact ⟨rfl,rfl,by decide⟩

theorem later_codebook_change_does_not_reinterpret_old_reply :
    historicalSignal repairedMeaning (0,loggedSuccess) = some false ∧
    (signal unknownMeaning loggedSuccess.envelope) = .error .unknownStatusMeaning := by decide

theorem later_standardized_code_preserves_original_544_report :
    MissingStandardizedErrorHandling (standardModel repaired) (1,badReport) ∧
    producedCodeReport repaired (3,goodReport) := by
  exact ⟨nonstandard_inspection _ _ (by decide) (by decide) (by decide),by decide⟩

theorem later_page_configuration_repair_preserves_original_756 :
    MissingCustomErrorPage (pageModel repairedConfiguration) 0 := by
  refine ⟨?_,execution,(0,pageResponse .frameworkDetailed [2,7]),.remote,?_,?_,rfl⟩
  · change atFrame repairedConfiguration 0 (fun _ _ => True)
    decide
  · change producedExecution repairedConfiguration 0 execution ∧ (errorCase execution.result).isSome = true
    exact ⟨by decide,rfl⟩
  · change 0 = 0 ∧ _ ∧ _ ∧ _ ∧ producedResponse repairedConfiguration 0 _
    exact ⟨rfl,rfl,rfl,rfl,by decide⟩

theorem repaired_request_has_real_truthful_status_and_custom_page :
    (repaired.result.state.responses[1]?).map (fun response => (response.envelope,response.page.map Generated.factory)) =
      some (⟨some 500,none⟩,some (.developer .ordinary)) ∧
    (repairedConfiguration.result.state.responses[1]?).map (fun response => response.page.map Generated.factory) =
      some (some (.developer .ordinary)) := by decide

theorem original_frame_retains_admission_and_append_only_history :
    (repaired.frames[0]?).map Frame.invocation =
      some ⟨badCode,some { environment with configuration := some (.j2ee noCustom) },request failureInput⟩ ∧
    (repaired.frames[1]?).map (fun frame => frame.before.history.length) = some 1 ∧
    repaired.result.history.length = 4 ∧
    (repaired.frames[0]?).map (fun frame => frame.after.history) =
      some [⟨1,summary (workflow badCode { environment with configuration := some (.j2ee noCustom) })⟩] := by decide

theorem j2ee_literal_no_mapping_requires_no_file_domain_or_page_definition :
    inspectConfiguration (configurationOnly (.j2ee noCustom)) = .ok noPageReport ∧
    (captured code (configurationOnly (.j2ee noCustom)) [.inspectConfiguration]).result.state.failure = none ∧
    (captured code (configurationOnly (.j2ee noCustom)) [.inspectConfiguration]).result.state.executions = [] := by decide

theorem aspnet_configuration_modes_require_no_file_domain_or_page_definition :
    ∀ mode ∈ [Mode.off,.on,.remoteOnly],
      inspectConfiguration (configurationOnly (.aspNet mode none)) = .ok (aspReport mode) ∧
      (captured code (configurationOnly (.aspNet mode none)) [.inspectConfiguration]).result.state.failure = none := by decide

theorem unknown_coverage_domain_fails_instead_of_becoming_empty :
    inspectCoverage (configurationOnly (.j2ee noCustom)) = .error .unknownFile ∧
    (captured code (configurationOnly (.j2ee noCustom)) [.inspectCoverage]).result.state.coverageReports = [] ∧
    (captured code (configurationOnly (.j2ee noCustom)) [.inspectCoverage]).result.state.trace =
      [.attempt 1 (some .inspectCoverage),.error .unknownFile] := by decide

theorem last_log_writer_failure_has_no_fabricated_unterminated_error :
    let source := { code with definitions := [(0,[.log (.append (.literal 4) (.literal 3))]),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] }
    let failed := workflow source environment [failureInput] (some 1)
    failed.logs = [(0,[4])] ∧ failed.pending = [3] ∧ failed.failure = some .writerFull ∧
      failed.trace = [.attempt 1 (some failureInput),.performed execution,.identified 0,
        .selected 0 [.log (.append (.literal 4) (.literal 3))],.logged 0 0 2,.written (.log 0) 4,.error .writerFull] := by decide

theorem last_page_writer_failure_keeps_only_real_first_failure :
    let source := { code with definitions := [(0,[.page]),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] }
    let failed := workflow source { environment with configuration := some (.j2ee ⟨[],[],some .sensitive⟩) } [failureInput] (some 1)
    failed.outputs = [(0,[3])] ∧ failed.pending = [7] ∧ failed.failure = some .writerFull ∧
      failed.responses = [] ∧ (failed.trace.filterMap fun event => match event with | .error reason => some reason | _ => none) = [.writerFull] := by decide

theorem truthful_status_excludes_392_and_actual_custom_page_excludes_756 :
    ¬ MissingReportOfErrorCondition (producerModel (captured)) 0 ∧
    ¬ MissingCustomErrorPage (pageModel (captured)) 0 := by
  constructor
  · apply truthful_reply_excludes_392
    intro response actual
    change response ∈ [pageResponse (.developer .ordinary) [3]] ∧ _ at actual
    have same := List.mem_singleton.mp actual.1
    cases same
    rfl
  · apply custom_reply_excludes_756
    intro response actual
    change response ∈ [pageResponse (.developer .ordinary) [3]] ∧ _ at actual
    have same := List.mem_singleton.mp actual.1
    cases same
    rfl

def inlineCode : Code := ⟨[
  ((.calculation,.http),.inline httpFatal),((.calculation,.library),.inline libraryFailure),
  ((.document,.http),.inline httpWarning),((.document,.library),.inline libraryFailure)],[]⟩
def adHocCode : Code := { code with definitions := [(0,[.status 500,.finish]),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] }
def standardBadSignal : Strategy := { strategy with methods := [
  ((.fatal,.http),[logOnly]),((.recoverable,.http),[httpWarning]),
  ((.fatal,.library),[libraryFailure]),((.recoverable,.library),[libraryFailure])] }
def bothStatuses : J2EEConfig := ⟨[(404,.ordinary),(500,.ordinary)],[],none⟩
def harmlessDefault : Environment := { environment with configuration := some (.j2ee noCustom),framework := some ⟨⟨.literal 2,[]⟩,⟨.literal 2,[]⟩⟩ }
def sensitivity : List (Nat × Bool) := (List.range 30).map fun value => (value,value == 7)
def sensitiveCustom : Environment := { environment with configuration := some (.j2ee ⟨[],[],some .sensitive⟩) }

theorem truthful_library_return_excludes_392_without_consumer :
    ¬ MissingReportOfErrorCondition (producerModel (captured code environment [failureInput .library])) 0 := by
  apply truthful_reply_excludes_392
  intro response actual
  change response ∈ [returnedFailure] ∧ _ at actual
  have same := List.mem_singleton.mp actual.1
  cases same
  rfl

theorem known_missing_library_signal_is_distinct_from_unknown_status_evidence :
    (workflow { code with definitions := [(0,httpFatal),(1,httpWarning),(2,logOnly),(3,libraryFailure)] }
      environment [failureInput .library]).responses.map Response.envelope = [⟨none,none⟩] ∧
    signal environment ⟨none,none⟩ = .ok false ∧
    signal unknownMeaning ⟨some 200,none⟩ = .error .unknownStatusMeaning := by decide

theorem actual_success_cannot_supply_an_encountered_error :
    ¬ MissingReportOfErrorCondition (producerModel (captured code environment [.invoke (.divide .one .one) .http .remote])) 0 := by
  rintro ⟨_,event,reply,actual,failed,_,_⟩
  change event ∈ [⟨0,.divide .one .one,.http,.remote,none,.value 1⟩] ∧ _ at actual
  have same := List.mem_singleton.mp actual.1
  cases same
  cases failed

theorem actual_error_without_completed_return_is_not_missing_report_evidence :
    ¬ MissingReportOfErrorCondition (producerModel (captured code environment [failureInput] (some 0))) 0 := by
  rintro ⟨_,event,⟨index,response⟩,_,_,⟨same,_,actual⟩,_⟩
  cases same
  change response ∈ [] ∧ _ at actual
  exact List.not_mem_nil actual.1

theorem unknown_meaning_keeps_actual_committed_reply_and_explicit_error :
    (workflow badCode unknownMeaning).responses = [loggedSuccess] ∧
    (workflow badCode unknownMeaning).failure = some .unknownStatusMeaning ∧
    (workflow badCode unknownMeaning).trace.drop 6 = [.returned loggedSuccess,.error .unknownStatusMeaning] ∧
    historicalSignal (captured badCode unknownMeaning) (0,loggedSuccess) = none := by decide

theorem standardization_and_truthful_reporting_are_independent :
    (inspectCode badCode { environment with strategies := some [standardBadSignal] }).map standardized = .ok true ∧
    (workflow badCode { environment with strategies := some [standardBadSignal] }).responses = [loggedSuccess] ∧
    (inspectCode adHocCode environment).map standardized = .ok false ∧
    (workflow adHocCode).responses.map Response.envelope = [⟨some 500,none⟩] := by decide

theorem inline_templates_can_follow_the_same_real_standard :
    (inspectCode inlineCode environment).map standardized = .ok true ∧
    (workflow inlineCode).responses = [pageResponse (.developer .ordinary) [3]] := by decide

theorem compliant_standard_excludes_544_without_requiring_shared_helper :
    ¬ MissingStandardizedErrorHandling (standardModel (captured code environment [.inspectCode])) (0,goodReport) := by
  apply standardized_handling_excludes_544
  exact ⟨strategy,by decide,by decide⟩

theorem unexercised_changed_handler_is_still_in_the_code_wide_check :
    let source := { code with definitions := [(0,httpFatal),(1,httpWarning),(2,libraryFailure),(3,logOnly)] }
    (workflow source).responses = [pageResponse (.developer .ordinary) [3]] ∧
    (inspectCode source environment).map standardized = .ok false := by decide

theorem missing_and_equal_duplicate_strategy_evidence_are_errors :
    inspectCode code { environment with strategies := none } = .error .unknownStrategies ∧
    inspectCode code { environment with strategies := some [strategy,strategy] } = .error .ambiguousStrategy ∧
    inspectCode code { environment with severity := some [(.calculation,.fatal),(.calculation,.fatal),(.document,.recoverable)] } = .error .ambiguousSeverity ∧
    inspectCode { code with definitions := (0,httpFatal) :: code.definitions } environment = .error .ambiguousDefinition := by decide

theorem status_exception_and_last_chance_mappings_have_actual_selection_semantics :
    selectPage (.j2ee bothStatuses) .remote .runtime = .ok (.developer .ordinary) ∧
    selectPage (.j2ee ⟨[(500,.ordinary)],[(.runtime,.sensitive)],some .unknown⟩) .remote .runtime = .ok (.developer .sensitive) ∧
    selectPage (.j2ee allCustom) .remote .notFound = .ok (.developer .ordinary) ∧
    (inspectCoverage { environment with configuration := some (.j2ee bothStatuses) }).map CoverageReport.coverage =
      .ok [(.runtime,true),(.notFound,true)] := by decide

theorem coverage_checks_only_actual_selected_page_definitions_and_explicit_domain :
    inspectCoverage { environment with configuration := some (.j2ee ⟨[(404,.unknown)],[],none⟩) } = .error .unknownPage ∧
    (inspectCoverage { environment with configuration := some (.j2ee ⟨[(401,.unknown)],[],some .ordinary⟩) }).map CoverageReport.coverage =
      .ok [(.runtime,true),(.notFound,true)] ∧
    inspectCoverage { environment with files := (.present,⟨20,true⟩) :: environment.files } = .error .ambiguousFile := by decide

theorem equal_duplicate_configuration_mapping_is_not_silently_accepted :
    inspectConfiguration { environment with configuration := some (.j2ee ⟨[(404,.ordinary),(404,.ordinary)],[],none⟩) } = .error .ambiguousStatusMapping ∧
    inspectConfiguration { environment with configuration := some (.j2ee ⟨[],[(.runtime,.ordinary),(.runtime,.ordinary)],none⟩) } = .error .ambiguousExceptionMapping := by decide

theorem aspnet_off_is_configuration_12_without_any_error_request :
    ASPNETMissingCustomErrorPage (aspNetModel (captured code (configurationOnly (.aspNet .off none)) [.inspectConfiguration])) (0,aspReport .off) := by
  refine ⟨?_,⟨.off,none,rfl⟩,?_,.remote,rfl,rfl⟩
  · change producedConfigurationReport (captured code (configurationOnly (.aspNet .off none)) [.inspectConfiguration]) (0,aspReport .off)
    decide
  · change producedConfigurationReport (captured code (configurationOnly (.aspNet .off none)) [.inspectConfiguration]) (0,aspReport .off)
    decide

theorem aspnet_on_and_remote_only_exclude_12_for_relevant_remote_audience :
    ∀ mode ∈ [Mode.on,.remoteOnly],
      ¬ ASPNETMissingCustomErrorPage (aspNetModel (captured code (configurationOnly (.aspNet mode none)) [.inspectConfiguration])) (0,aspReport mode) := by
  intro mode contained
  apply enabled_relevant_audience_excludes_12
  intro audience relevant
  change audience = .remote at relevant
  cases relevant
  change some (enabled mode .remote) = some true
  rcases List.mem_cons.mp contained with same | rest
  · cases same; rfl
  · have same := List.mem_singleton.mp rest
    cases same; rfl

theorem custom_sensitive_response_is_custom_even_with_actual_sensitive_content :
    (workflow code sensitiveCustom).outputs = [(0,[3,7])] ∧
    ¬ MissingCustomErrorPage (pageModel (captured code sensitiveCustom)) 0 := by
  refine ⟨by decide,?_⟩
  apply custom_reply_excludes_756
  intro response actual
  change response ∈ [pageResponse (.developer .sensitive) [3,7]] ∧ _ at actual
  have same := List.mem_singleton.mp actual.1
  cases same
  rfl

theorem nonsensitive_framework_default_still_establishes_756_without_read :
    MissingCustomErrorPage (pageModel (captured code harmlessDefault)) 0 ∧
    (workflow code harmlessDefault).readings = [(0,.notRequested)] := by
  refine ⟨?_,by decide⟩
  refine ⟨?_,execution,(0,pageResponse .frameworkDetailed [2]),.remote,?_,?_,rfl⟩
  · change atFrame (captured code harmlessDefault) 0 (fun _ _ => True)
    decide
  · change producedExecution (captured code harmlessDefault) 0 execution ∧ (errorCase execution.result).isSome = true
    exact ⟨by decide,rfl⟩
  · change 0 = 0 ∧ _ ∧ _ ∧ _ ∧ producedResponse (captured code harmlessDefault) 0 _
    exact ⟨rfl,rfl,rfl,rfl,by decide⟩

theorem restricted_remote_framework_response_excludes_756 :
    ¬ MissingCustomErrorPage (pageModel (captured code { environment with configuration := some (.aspNet .remoteOnly none) })) 0 := by
  apply custom_reply_excludes_756
  intro response actual
  change response ∈ [pageResponse .frameworkRestricted [2]] ∧ _ at actual
  have same := List.mem_singleton.mp actual.1
  cases same
  rfl

theorem unknown_and_unsupported_inputs_preserve_exact_error_logs :
    (evaluate code none (request failureInput) (initial (some 30))).trace = [.attempt 1 (some failureInput),.error .unknownEnvironment] ∧
    (evaluate code (some environment) { request failureInput with input := none } (initial (some 30))).trace = [.attempt 1 none,.error .unknownInput] ∧
    (workflow code environment [.unsupported]).trace = [.attempt 1 (some .unsupported),.error .unsupported] ∧
    (workflow { code with definitions := [(0,[.value 1,.finish]),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] }).failure = some .unsupportedProtocol := by decide

theorem first_failure_secondary_errors_and_every_ordered_audit_are_retained :
    let first := fail (initial (some 2)) .writerFull
    let second := fail first .unknownInput
    second.failure = some .writerFull ∧ second.trace = [.error .writerFull,.error .unknownInput] ∧
      (summary second).trace = [.error .writerFull,.error .unknownInput] := by decide

theorem every_fresh_actual_call_appends_complete_redacted_summary :
    ∀ source available item state history, state.failure = none →
      execute (evaluate source) available item state history =
        (evaluate source available item state,history ++ [⟨item.occurrence,summary (evaluate source available item state)⟩]) := by
  intro source available item state history fresh
  exact execute_fresh _ _ _ _ _ fresh

theorem stopped_calls_preserve_state_and_history_before_inspecting_new_input :
    ∀ source available item state history reason, state.failure = some reason →
      execute (evaluate source) available item state history = (state,history) := by
  intro source available item state history reason failed
  exact execute_failed _ _ _ _ _ _ failed

theorem forged_response_without_actual_execution_never_becomes_model_evidence :
    ¬ producedResponse (captured code environment [.inspectConfiguration]) 0 loggedSuccess ∧
    ¬ producedExecution (captured code environment [.inspectConfiguration]) 0 execution ∧
    ¬ producedResponse (captured) 1 (pageResponse (.developer .ordinary) [3]) := by decide

theorem actual_call_domain_covers_every_supported_call_and_unknown_is_rejected :
    (∀ input : CallInput, input ∈ domain ∨ input = .file .unknown) ∧
    perform (.file .unknown) { environment with files := (.unknown,⟨22,false⟩) :: environment.files } = .error .unknownFile := by
  refine ⟨?_,by decide⟩
  intro input
  cases input with
  | divide numerator denominator => cases numerator <;> cases denominator <;> decide
  | file key => cases key <;> decide

theorem complete_handling_scope_covers_every_typed_site_protocol :
    ∀ place : Site, ∀ protocol : Protocol, (place,protocol) ∈ sites := by
  intro place protocol
  cases place <;> cases protocol <;> decide

theorem file_errors_come_from_actual_host_file_outcomes :
    perform (.file .missing) environment = .ok (some ⟨21,false⟩,.missingFile 21) ∧
    perform (.file .present) environment = .ok (some ⟨20,true⟩,.value 1) ∧
    perform (.divide .one .zero) environment = .ok (none,.divisionByZero) := by decide

theorem unknown_initial_status_and_equal_duplicate_signal_codes_are_explicit_errors :
    (workflow badCode { environment with initialStatus := none }).failure = some .unknownInitialStatus ∧
    (workflow badCode { environment with initialStatus := none }).responses = [] ∧
    (workflow badCode { environment with statusMeaning := some [(200,false),(200,false)] }).failure = some .ambiguousStatusMeaning ∧
    (workflow badCode { environment with statusMeaning := some [(200,false),(200,false)] }).responses = [loggedSuccess] ∧
    signal { environment with valueMeaning := some [(1,true),(1,true)] } ⟨none,some 1⟩ = .error .ambiguousValueMeaning := by decide

theorem unknown_page_and_observer_retain_prior_logs_and_actual_committed_response :
    (workflow code { environment with pages := [] }).logs = [(0,[4])] ∧
    (workflow code { environment with pages := [] }).failure = some .unknownPage ∧
    (evaluate code (some environment) { request failureInput with observer := none } (initial (some 30))).responses =
      [pageResponse (.developer .ordinary) [3]] ∧
    (evaluate code (some environment) { request failureInput with observer := none } (initial (some 30))).failure =
      some (.observation .unknownObservation) := by decide

def classificationFreeLogHost : Environment := { configurationOnly (.j2ee noCustom) with configuration := none,initialStatus := some 200,statusMeaning := some [(200,false)] }
def default200Body : Body := [.log (.literal 4),.page,.finish]
def default200Code : Code := { code with definitions := [(0,default200Body),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] }
def default200Response : Response := { pageResponse .frameworkDetailed [2,7] with envelope := ⟨some 200,none⟩ }
def observationFailureRun (observer : Option (Option Nat)) : ActualRun := capture (some 30) [] [
  ⟨default200Code,some { environment with configuration := some (.j2ee noCustom),access := none },
    { request failureInput with observer := observer,publication := some 0 }⟩]

theorem actual_log_write_requires_no_classification_or_unrelated_configuration :
    (workflow badCode classificationFreeLogHost).logs = [(0,[4])] ∧
    (workflow badCode classificationFreeLogHost).responses = [loggedSuccess] ∧
    (workflow badCode classificationFreeLogHost).failure = none := by decide

theorem custom_page_sensitive_classification_is_independent_host_evidence :
    (7,true) ∈ sensitivity ∧ 7 ∈ (workflow code sensitiveCustom).outputs.flatMap Prod.snd ∧
    (workflow code sensitiveCustom).responses.map (fun response => response.page.map Generated.factory) =
      [some (.developer .sensitive)] := by decide

theorem unknown_read_evidence_does_not_revoke_actual_return_or_missing_signal :
    ∀ observer ∈ [none,some (some 1)],
    MissingReportOfErrorCondition (producerModel (observationFailureRun observer)) 0 ∧
    MissingCustomErrorPage (pageModel (observationFailureRun observer)) 0 ∧
    (observationFailureRun observer).result.state.responses = [default200Response] ∧
    (observationFailureRun observer).result.state.failure =
      some (.observation (if observer.isNone then .unknownObservation else .unknownAccess)) := by
  intro observer contained
  rcases List.mem_cons.mp contained with same | rest
  · cases same
    refine ⟨?_,?_,by decide,by decide⟩
    · refine ⟨?_,execution,(0,default200Response),?_,rfl,?_,rfl⟩
      · change atFrame (observationFailureRun none) 0 (fun _ _ => True)
        decide
      · change producedExecution (observationFailureRun none) 0 execution
        decide
      · change 0 = 0 ∧ _ ∧ producedResponse (observationFailureRun none) 0 default200Response
        exact ⟨rfl,rfl,by decide⟩
    · refine ⟨?_,execution,(0,default200Response),.remote,?_,?_,rfl⟩
      · change atFrame (observationFailureRun none) 0 (fun _ _ => True)
        decide
      · change producedExecution (observationFailureRun none) 0 execution ∧ _
        exact ⟨by decide,rfl⟩
      · change 0 = 0 ∧ _ ∧ _ ∧ _ ∧ producedResponse (observationFailureRun none) 0 default200Response
        exact ⟨rfl,rfl,rfl,rfl,by decide⟩
  · have same := List.mem_singleton.mp rest
    cases same
    refine ⟨?_,?_,by decide,by decide⟩
    · refine ⟨?_,execution,(0,default200Response),?_,rfl,?_,rfl⟩
      · change atFrame (observationFailureRun (some (some 1))) 0 (fun _ _ => True)
        decide
      · change producedExecution (observationFailureRun (some (some 1))) 0 execution
        decide
      · change 0 = 0 ∧ _ ∧ producedResponse (observationFailureRun (some (some 1))) 0 default200Response
        exact ⟨rfl,rfl,by decide⟩
    · refine ⟨?_,execution,(0,default200Response),.remote,?_,?_,rfl⟩
      · change atFrame (observationFailureRun (some (some 1))) 0 (fun _ _ => True)
        decide
      · change producedExecution (observationFailureRun (some (some 1))) 0 execution ∧ _
        exact ⟨by decide,rfl⟩
      · change 0 = 0 ∧ _ ∧ _ ∧ _ ∧ producedResponse (observationFailureRun (some (some 1))) 0 default200Response
        exact ⟨rfl,rfl,rfl,rfl,by decide⟩

theorem opaque_handler_and_standard_template_never_certify_complete_inventory :
    inspectCode { code with definitions := [(0,[.unsupported]),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] } environment = .error .unsupported ∧
    inspectCode { code with handlers := ((.calculation,.http),.inline [.unsupported]) :: code.handlers.tail } environment = .error .unsupported ∧
    inspectCode code { environment with strategies := some [{ strategy with methods := [
      ((.fatal,.http),[[.unsupported]]),((.recoverable,.http),[httpWarning]),
      ((.fatal,.library),[libraryFailure]),((.recoverable,.library),[libraryFailure])] }] } = .error .unsupported := by decide

theorem known_erroneous_bodies_remain_complete_nonstandard_code :
    (inspectCode { code with definitions := [(0,[]),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] } environment).map standardized = .ok false ∧
    (inspectCode { code with definitions := [(0,[.value 1,.finish]),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] } environment).map standardized = .ok false := by decide

theorem finish_and_first_failure_skip_unexecuted_suffix_without_erasing_static_unknown :
    let finished := { code with definitions := [(0,[.finish,.unsupported]),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] }
    let failed := { code with definitions := [(0,[.log (.literal 4),.unsupported]),(1,httpWarning),(2,libraryFailure),(3,libraryFailure)] }
    (workflow finished).responses = [loggedSuccess] ∧ (workflow finished).failure = none ∧
    inspectCode finished environment = .error .unsupported ∧
    (workflow failed environment [failureInput] (some 0)).failure = some .writerFull ∧
    ((workflow failed environment [failureInput] (some 0)).trace.filterMap fun event => match event with | .error reason => some reason | _ => none) = [.writerFull] := by decide

end CWE.ErrorHandlingPolicyExamples
