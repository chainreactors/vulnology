import VulnologyExamples.ErrorHandlingPolicyExamples

namespace VulnologyTests.Proofs.ErrorHandlingPolicyExamples

theorem error_handling_policy_actual_log_only_catch_returns_known_200_without_failure_signal : (
@CWE.MissingReportOfErrorCondition
  Nat CWE.ErrorHandlingPolicyRuntime.Execution (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response)
  (CWE.ErrorHandlingPolicyRuntime.producerModel
    (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.badCode
      CWE.ErrorHandlingPolicyExamples.environment
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
        (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
          CWE.ErrorHandlingPolicyRuntime.Audience.remote)
        (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
      (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
  (@OfNat.ofNat Nat 0 (instOfNatNat 0))
) :=
CWE.ErrorHandlingPolicyExamples.actual_log_only_catch_returns_known_200_without_failure_signal

theorem error_handling_policy_real_library_return_requires_no_http_status_or_consumer : (
And
  (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
        CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.library
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Response CWE.ErrorHandlingPolicyExamples.returnedFailure
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
  (And
    (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
      (CWE.ErrorHandlingPolicyRuntime.signal CWE.ErrorHandlingPolicyExamples.environment
        CWE.ErrorHandlingPolicyExamples.returnedFailure.envelope)
      (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure Bool true))
    (@Eq (List (Prod Nat (List Nat)))
      (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
          CWE.ErrorHandlingPolicyExamples.environment
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.library
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).outputs
      (@List.nil (Prod Nat (List Nat)))))
) :=
CWE.ErrorHandlingPolicyExamples.real_library_return_requires_no_http_status_or_consumer

theorem error_handling_policy_code_wide_standardization_is_checked_without_error_request : (
And
  (@CWE.MissingStandardizedErrorHandling (Prod Nat CWE.ErrorHandlingPolicyRuntime.CodeReport)
    CWE.ErrorHandlingPolicyRuntime.Strategy
    (CWE.ErrorHandlingPolicyRuntime.standardModel
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.badCode
        CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectCode
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
    (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.CodeReport (@OfNat.ofNat Nat 0 (instOfNatNat 0))
      CWE.ErrorHandlingPolicyExamples.badReport))
  (@Eq (List CWE.ErrorHandlingPolicyRuntime.Execution)
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
        CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectCode
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).executions
    (@List.nil CWE.ErrorHandlingPolicyRuntime.Execution))
) :=
CWE.ErrorHandlingPolicyExamples.code_wide_standardization_is_checked_without_error_request

theorem error_handling_policy_different_severity_methods_share_a_real_standard : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport)
    (CWE.ErrorHandlingPolicyRuntime.inspectCode CWE.ErrorHandlingPolicyExamples.code
      CWE.ErrorHandlingPolicyExamples.environment)
    (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport
      CWE.ErrorHandlingPolicyExamples.goodReport))
  (And (@Eq Bool (CWE.ErrorHandlingPolicyRuntime.standardized CWE.ErrorHandlingPolicyExamples.goodReport) true)
    (@Ne CWE.ErrorHandlingPolicyRuntime.Body CWE.ErrorHandlingPolicyExamples.httpFatal
      CWE.ErrorHandlingPolicyExamples.httpWarning))
) :=
CWE.ErrorHandlingPolicyExamples.different_severity_methods_share_a_real_standard

theorem error_handling_policy_j2ee_without_any_mapping_is_configuration_evidence_without_request : (
@CWE.J2EEMissingCustomErrorPage
  (Prod Nat CWE.ErrorHandlingPolicyRuntime.ConfigurationReport) CWE.ErrorHandlingPolicyRuntime.ErrorCase
  CWE.ErrorHandlingPolicyRuntime.PageKey
  (CWE.ErrorHandlingPolicyRuntime.j2eeModel
    (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
      (let __src := CWE.ErrorHandlingPolicyExamples.environment;
      CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
        (@some CWE.ErrorHandlingPolicyRuntime.Configuration
          (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.noCustom))
        __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectConfiguration
        (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
      (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
  (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.ConfigurationReport (@OfNat.ofNat Nat 0 (instOfNatNat 0))
    CWE.ErrorHandlingPolicyExamples.noPageReport)
) :=
CWE.ErrorHandlingPolicyExamples.j2ee_without_any_mapping_is_configuration_evidence_without_request

theorem error_handling_policy_partial_404_configuration_has_an_uncovered_actual_possible_case : (
@CWE.J2EEUncoveredErrorCase
  (Prod Nat CWE.ErrorHandlingPolicyRuntime.CoverageReport) CWE.ErrorHandlingPolicyRuntime.ErrorCase
  CWE.ErrorHandlingPolicyRuntime.PageKey
  (CWE.ErrorHandlingPolicyRuntime.j2eeCoverageModel
    (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
      (let __src := CWE.ErrorHandlingPolicyExamples.environment;
      CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
        (@some CWE.ErrorHandlingPolicyRuntime.Configuration
          (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.partialPages))
        __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectCoverage
        (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
      (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
  (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.CoverageReport (@OfNat.ofNat Nat 0 (instOfNatNat 0))
    CWE.ErrorHandlingPolicyExamples.partialCoverage)
) :=
CWE.ErrorHandlingPolicyExamples.partial_404_configuration_has_an_uncovered_actual_possible_case

theorem error_handling_policy_partial_configuration_is_not_literal_absence_of_all_pages : (
Not
  (@CWE.J2EEMissingCustomErrorPage (Prod Nat CWE.ErrorHandlingPolicyRuntime.ConfigurationReport)
    CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey
    (CWE.ErrorHandlingPolicyRuntime.j2eeModel
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
        (let __src := CWE.ErrorHandlingPolicyExamples.environment;
        CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
          (@some CWE.ErrorHandlingPolicyRuntime.Configuration
            (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.partialPages))
          __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectConfiguration
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
    (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.ConfigurationReport (@OfNat.ofNat Nat 0 (instOfNatNat 0))
      CWE.ErrorHandlingPolicyExamples.partialReport))
) :=
CWE.ErrorHandlingPolicyExamples.partial_configuration_is_not_literal_absence_of_all_pages

theorem error_handling_policy_actual_uncovered_500_returns_noncustom_without_actual_user_read : (
@CWE.MissingCustomErrorPage
  Nat CWE.ErrorHandlingPolicyRuntime.Execution (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response)
  CWE.ErrorHandlingPolicyRuntime.Audience
  (CWE.ErrorHandlingPolicyRuntime.pageModel
    (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
      (let __src := CWE.ErrorHandlingPolicyExamples.environment;
      CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
        (@some CWE.ErrorHandlingPolicyRuntime.Configuration
          (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.partialPages))
        __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
        (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
          CWE.ErrorHandlingPolicyRuntime.Audience.remote)
        (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
      (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
  (@OfNat.ofNat Nat 0 (instOfNatNat 0))
) :=
CWE.ErrorHandlingPolicyExamples.actual_uncovered_500_returns_noncustom_without_actual_user_read

theorem error_handling_policy_remote_only_without_redirect_selects_restricted_custom_error_behavior : (
And
  (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
        (let __src := CWE.ErrorHandlingPolicyExamples.environment;
        CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
          (@some CWE.ErrorHandlingPolicyRuntime.Configuration
            (CWE.ErrorHandlingPolicyRuntime.Configuration.aspNet CWE.ErrorHandlingPolicyRuntime.Mode.remoteOnly
              (@none CWE.ErrorHandlingPolicyRuntime.PageKey)))
          __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Response
      (CWE.ErrorHandlingPolicyExamples.pageResponse CWE.ErrorHandlingPolicyRuntime.Factory.frameworkRestricted
        (@List.cons Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil Nat))
        CWE.ErrorHandlingPolicyRuntime.Audience.remote)
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
  (And
    (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
      (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
          (let __src := CWE.ErrorHandlingPolicyExamples.environment;
          CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
            (@some CWE.ErrorHandlingPolicyRuntime.Configuration
              (CWE.ErrorHandlingPolicyRuntime.Configuration.aspNet CWE.ErrorHandlingPolicyRuntime.Mode.remoteOnly
                (@none CWE.ErrorHandlingPolicyRuntime.PageKey)))
            __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).readings
      (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
        (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          CWE.InformationExposureRuntime.Reading.notRequested)
        (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
    (And
      (@Eq Bool
        (CWE.ErrorHandlingPolicyRuntime.enabled CWE.ErrorHandlingPolicyRuntime.Mode.remoteOnly
          CWE.ErrorHandlingPolicyRuntime.Audience.remote)
        true)
      (@Eq Bool (CWE.ErrorHandlingPolicyRuntime.customized CWE.ErrorHandlingPolicyRuntime.Factory.frameworkRestricted)
        true)))
) :=
CWE.ErrorHandlingPolicyExamples.remote_only_without_redirect_selects_restricted_custom_error_behavior

theorem error_handling_policy_remote_only_local_detail_does_not_disable_remote_policy : (
And
  (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
        (let __src := CWE.ErrorHandlingPolicyExamples.environment;
        CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
          (@some CWE.ErrorHandlingPolicyRuntime.Configuration
            (CWE.ErrorHandlingPolicyRuntime.Configuration.aspNet CWE.ErrorHandlingPolicyRuntime.Mode.remoteOnly
              (@none CWE.ErrorHandlingPolicyRuntime.PageKey)))
          __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.onsite)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Response
      (CWE.ErrorHandlingPolicyExamples.pageResponse CWE.ErrorHandlingPolicyRuntime.Factory.frameworkDetailed
        (@List.cons Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2))
          (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7)) (@List.nil Nat)))
        CWE.ErrorHandlingPolicyRuntime.Audience.onsite)
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
  (And
    (@Eq Bool
      (CWE.ErrorHandlingPolicyRuntime.enabled CWE.ErrorHandlingPolicyRuntime.Mode.remoteOnly
        CWE.ErrorHandlingPolicyRuntime.Audience.remote)
      true)
    (@Eq Bool
      (CWE.ErrorHandlingPolicyRuntime.enabled CWE.ErrorHandlingPolicyRuntime.Mode.remoteOnly
        CWE.ErrorHandlingPolicyRuntime.Audience.onsite)
      false))
) :=
CWE.ErrorHandlingPolicyExamples.remote_only_local_detail_does_not_disable_remote_policy

theorem error_handling_policy_later_handler_repair_preserves_the_actual_392_occurrence : (
@CWE.MissingReportOfErrorCondition
  Nat CWE.ErrorHandlingPolicyRuntime.Execution (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response)
  (CWE.ErrorHandlingPolicyRuntime.producerModel CWE.ErrorHandlingPolicyExamples.repaired)
  (@OfNat.ofNat Nat 0 (instOfNatNat 0))
) :=
CWE.ErrorHandlingPolicyExamples.later_handler_repair_preserves_the_actual_392_occurrence

theorem error_handling_policy_later_codebook_change_does_not_reinterpret_old_reply : (
And
  (@Eq (Option Bool)
    (CWE.ErrorHandlingPolicyRuntime.historicalSignal CWE.ErrorHandlingPolicyExamples.repairedMeaning
      (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Response (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        CWE.ErrorHandlingPolicyExamples.loggedSuccess))
    (@some Bool false))
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
    (CWE.ErrorHandlingPolicyRuntime.signal CWE.ErrorHandlingPolicyExamples.unknownMeaning
      CWE.ErrorHandlingPolicyExamples.loggedSuccess.envelope)
    (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure Bool
      CWE.ErrorHandlingPolicyRuntime.Failure.unknownStatusMeaning))
) :=
CWE.ErrorHandlingPolicyExamples.later_codebook_change_does_not_reinterpret_old_reply

theorem error_handling_policy_later_standardized_code_preserves_original_544_report : (
And
  (@CWE.MissingStandardizedErrorHandling (Prod Nat CWE.ErrorHandlingPolicyRuntime.CodeReport)
    CWE.ErrorHandlingPolicyRuntime.Strategy
    (CWE.ErrorHandlingPolicyRuntime.standardModel CWE.ErrorHandlingPolicyExamples.repaired)
    (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.CodeReport (@OfNat.ofNat Nat 1 (instOfNatNat 1))
      CWE.ErrorHandlingPolicyExamples.badReport))
  (CWE.ErrorHandlingPolicyRuntime.producedCodeReport CWE.ErrorHandlingPolicyExamples.repaired
    (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.CodeReport (@OfNat.ofNat Nat 3 (instOfNatNat 3))
      CWE.ErrorHandlingPolicyExamples.goodReport))
) :=
CWE.ErrorHandlingPolicyExamples.later_standardized_code_preserves_original_544_report

theorem error_handling_policy_later_page_configuration_repair_preserves_original_756 : (
@CWE.MissingCustomErrorPage Nat
  CWE.ErrorHandlingPolicyRuntime.Execution (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response)
  CWE.ErrorHandlingPolicyRuntime.Audience
  (CWE.ErrorHandlingPolicyRuntime.pageModel CWE.ErrorHandlingPolicyExamples.repairedConfiguration)
  (@OfNat.ofNat Nat 0 (instOfNatNat 0))
) :=
CWE.ErrorHandlingPolicyExamples.later_page_configuration_repair_preserves_original_756

theorem error_handling_policy_repaired_request_has_real_truthful_status_and_custom_page : (
And
  (@Eq (Option (Prod CWE.ErrorHandlingPolicyRuntime.Envelope (Option CWE.ErrorHandlingPolicyRuntime.Factory)))
    (@Option.map CWE.ErrorHandlingPolicyRuntime.Response
      (Prod CWE.ErrorHandlingPolicyRuntime.Envelope (Option CWE.ErrorHandlingPolicyRuntime.Factory))
      (fun response =>
        @Prod.mk CWE.ErrorHandlingPolicyRuntime.Envelope (Option CWE.ErrorHandlingPolicyRuntime.Factory)
          response.envelope
          (@Option.map CWE.ErrorHandlingPolicyRuntime.Generated CWE.ErrorHandlingPolicyRuntime.Factory
            CWE.ErrorHandlingPolicyRuntime.Generated.factory response.page))
      (@getElem? (List CWE.ErrorHandlingPolicyRuntime.Response) Nat CWE.ErrorHandlingPolicyRuntime.Response
        (fun as i => @LT.lt Nat instLTNat i (@List.length CWE.ErrorHandlingPolicyRuntime.Response as))
        (@List.instGetElem?NatLtLength CWE.ErrorHandlingPolicyRuntime.Response)
        CWE.ErrorHandlingPolicyExamples.repaired.result.state.responses (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
    (@some (Prod CWE.ErrorHandlingPolicyRuntime.Envelope (Option CWE.ErrorHandlingPolicyRuntime.Factory))
      (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Envelope (Option CWE.ErrorHandlingPolicyRuntime.Factory)
        (CWE.ErrorHandlingPolicyRuntime.Envelope.mk (@some Nat (@OfNat.ofNat Nat 500 (instOfNatNat 500))) (@none Nat))
        (@some CWE.ErrorHandlingPolicyRuntime.Factory
          (CWE.ErrorHandlingPolicyRuntime.Factory.developer CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)))))
  (@Eq (Option (Option CWE.ErrorHandlingPolicyRuntime.Factory))
    (@Option.map CWE.ErrorHandlingPolicyRuntime.Response (Option CWE.ErrorHandlingPolicyRuntime.Factory)
      (fun response =>
        @Option.map CWE.ErrorHandlingPolicyRuntime.Generated CWE.ErrorHandlingPolicyRuntime.Factory
          CWE.ErrorHandlingPolicyRuntime.Generated.factory response.page)
      (@getElem? (List CWE.ErrorHandlingPolicyRuntime.Response) Nat CWE.ErrorHandlingPolicyRuntime.Response
        (fun as i => @LT.lt Nat instLTNat i (@List.length CWE.ErrorHandlingPolicyRuntime.Response as))
        (@List.instGetElem?NatLtLength CWE.ErrorHandlingPolicyRuntime.Response)
        CWE.ErrorHandlingPolicyExamples.repairedConfiguration.result.state.responses
        (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
    (@some (Option CWE.ErrorHandlingPolicyRuntime.Factory)
      (@some CWE.ErrorHandlingPolicyRuntime.Factory
        (CWE.ErrorHandlingPolicyRuntime.Factory.developer CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary))))
) :=
CWE.ErrorHandlingPolicyExamples.repaired_request_has_real_truthful_status_and_custom_page

theorem error_handling_policy_original_frame_retains_admission_and_append_only_history : (
And
  (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Invocation)
    (@Option.map CWE.ErrorHandlingPolicyRuntime.Frame CWE.ErrorHandlingPolicyRuntime.Invocation
      CWE.ErrorHandlingPolicyRuntime.Frame.invocation
      (@getElem? (List CWE.ErrorHandlingPolicyRuntime.Frame) Nat CWE.ErrorHandlingPolicyRuntime.Frame
        (fun as i => @LT.lt Nat instLTNat i (@List.length CWE.ErrorHandlingPolicyRuntime.Frame as))
        (@List.instGetElem?NatLtLength CWE.ErrorHandlingPolicyRuntime.Frame)
        CWE.ErrorHandlingPolicyExamples.repaired.frames (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
    (@some CWE.ErrorHandlingPolicyRuntime.Invocation
      (CWE.ErrorHandlingPolicyRuntime.Invocation.mk CWE.ErrorHandlingPolicyExamples.badCode
        (@some CWE.ErrorHandlingPolicyRuntime.Environment
          (let __src := CWE.ErrorHandlingPolicyExamples.environment;
          CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
            (@some CWE.ErrorHandlingPolicyRuntime.Configuration
              (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.noCustom))
            __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access))
        (CWE.ErrorHandlingPolicyExamples.request
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)))))
  (And
    (@Eq (Option Nat)
      (@Option.map CWE.ErrorHandlingPolicyRuntime.Frame Nat
        (fun frame => @List.length CWE.ErrorHandlingPolicyRuntime.Audit frame.before.history)
        (@getElem? (List CWE.ErrorHandlingPolicyRuntime.Frame) Nat CWE.ErrorHandlingPolicyRuntime.Frame
          (fun as i => @LT.lt Nat instLTNat i (@List.length CWE.ErrorHandlingPolicyRuntime.Frame as))
          (@List.instGetElem?NatLtLength CWE.ErrorHandlingPolicyRuntime.Frame)
          CWE.ErrorHandlingPolicyExamples.repaired.frames (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
      (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
    (And
      (@Eq Nat
        (@List.length CWE.ErrorHandlingPolicyRuntime.Audit CWE.ErrorHandlingPolicyExamples.repaired.result.history)
        (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
      (@Eq (Option (List CWE.ErrorHandlingPolicyRuntime.Audit))
        (@Option.map CWE.ErrorHandlingPolicyRuntime.Frame (List CWE.ErrorHandlingPolicyRuntime.Audit)
          (fun frame => frame.after.history)
          (@getElem? (List CWE.ErrorHandlingPolicyRuntime.Frame) Nat CWE.ErrorHandlingPolicyRuntime.Frame
            (fun as i => @LT.lt Nat instLTNat i (@List.length CWE.ErrorHandlingPolicyRuntime.Frame as))
            (@List.instGetElem?NatLtLength CWE.ErrorHandlingPolicyRuntime.Frame)
            CWE.ErrorHandlingPolicyExamples.repaired.frames (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
        (@some (List CWE.ErrorHandlingPolicyRuntime.Audit)
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Audit
            (@CWE.AuditedEvaluation.Audit.mk CWE.ErrorHandlingPolicyRuntime.Summary
              (@OfNat.ofNat Nat 1 (instOfNatNat 1))
              (CWE.ErrorHandlingPolicyRuntime.summary
                (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
                  (let __src := CWE.ErrorHandlingPolicyExamples.environment;
                  CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
                    (@some CWE.ErrorHandlingPolicyRuntime.Configuration
                      (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.noCustom))
                    __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
                  (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
                    (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                      CWE.ErrorHandlingPolicyRuntime.Audience.remote)
                    (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
                  (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30))))))
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Audit))))))
) :=
CWE.ErrorHandlingPolicyExamples.original_frame_retains_admission_and_append_only_history

theorem error_handling_policy_j2ee_literal_no_mapping_requires_no_file_domain_or_page_definition : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.ConfigurationReport)
    (CWE.ErrorHandlingPolicyRuntime.inspectConfiguration
      (CWE.ErrorHandlingPolicyExamples.configurationOnly
        (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.noCustom)))
    (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.ConfigurationReport
      CWE.ErrorHandlingPolicyExamples.noPageReport))
  (And
    (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
              (CWE.ErrorHandlingPolicyExamples.configurationOnly
                (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.noCustom))
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectConfiguration
                (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).result.state.failure
      (@none CWE.ErrorHandlingPolicyRuntime.Failure))
    (@Eq (List CWE.ErrorHandlingPolicyRuntime.Execution)
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
              (CWE.ErrorHandlingPolicyExamples.configurationOnly
                (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.noCustom))
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectConfiguration
                (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).result.state.executions
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Execution)))
) :=
CWE.ErrorHandlingPolicyExamples.j2ee_literal_no_mapping_requires_no_file_domain_or_page_definition

theorem error_handling_policy_aspnet_configuration_modes_require_no_file_domain_or_page_definition : (
∀
  (mode : CWE.ErrorHandlingPolicyRuntime.Mode),
  @Membership.mem CWE.ErrorHandlingPolicyRuntime.Mode (List CWE.ErrorHandlingPolicyRuntime.Mode)
      (@List.instMembership CWE.ErrorHandlingPolicyRuntime.Mode)
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Mode CWE.ErrorHandlingPolicyRuntime.Mode.off
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Mode CWE.ErrorHandlingPolicyRuntime.Mode.on
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Mode CWE.ErrorHandlingPolicyRuntime.Mode.remoteOnly
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Mode))))
      mode →
    And
      (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.ConfigurationReport)
        (CWE.ErrorHandlingPolicyRuntime.inspectConfiguration
          (CWE.ErrorHandlingPolicyExamples.configurationOnly
            (CWE.ErrorHandlingPolicyRuntime.Configuration.aspNet mode (@none CWE.ErrorHandlingPolicyRuntime.PageKey))))
        (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.ConfigurationReport
          (CWE.ErrorHandlingPolicyExamples.aspReport mode)))
      (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
        (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
                (CWE.ErrorHandlingPolicyExamples.configurationOnly
                  (CWE.ErrorHandlingPolicyRuntime.Configuration.aspNet mode
                    (@none CWE.ErrorHandlingPolicyRuntime.PageKey)))
                (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
                  CWE.ErrorHandlingPolicyRuntime.Input.inspectConfiguration
                  (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
                (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).result.state.failure
        (@none CWE.ErrorHandlingPolicyRuntime.Failure))
) :=
CWE.ErrorHandlingPolicyExamples.aspnet_configuration_modes_require_no_file_domain_or_page_definition

theorem error_handling_policy_unknown_coverage_domain_fails_instead_of_becoming_empty : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CoverageReport)
    (CWE.ErrorHandlingPolicyRuntime.inspectCoverage
      (CWE.ErrorHandlingPolicyExamples.configurationOnly
        (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.noCustom)))
    (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CoverageReport
      CWE.ErrorHandlingPolicyRuntime.Failure.unknownFile))
  (And
    (@Eq (List CWE.ErrorHandlingPolicyRuntime.CoverageReport)
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
              (CWE.ErrorHandlingPolicyExamples.configurationOnly
                (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.noCustom))
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectCoverage
                (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).result.state.coverageReports
      (@List.nil CWE.ErrorHandlingPolicyRuntime.CoverageReport))
    (@Eq (List CWE.ErrorHandlingPolicyRuntime.Trace)
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
              (CWE.ErrorHandlingPolicyExamples.configurationOnly
                (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.noCustom))
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectCoverage
                (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).result.state.trace
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
        (CWE.ErrorHandlingPolicyRuntime.Trace.attempt (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@some CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectCoverage))
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
          (CWE.ErrorHandlingPolicyRuntime.Trace.error CWE.ErrorHandlingPolicyRuntime.Failure.unknownFile)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Trace)))))
) :=
CWE.ErrorHandlingPolicyExamples.unknown_coverage_domain_fails_instead_of_becoming_empty

theorem error_handling_policy_last_log_writer_failure_has_no_fabricated_unterminated_error : (
let source :=
  let __src := CWE.ErrorHandlingPolicyExamples.code;
  CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
    (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
      (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Command
          (CWE.ErrorHandlingPolicyRuntime.Command.log
            ((CWE.InformationExposureRuntime.Expr.literal (@OfNat.ofNat Nat 4 (instOfNatNat 4))).append
              (CWE.InformationExposureRuntime.Expr.literal (@OfNat.ofNat Nat 3 (instOfNatNat 3)))))
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Command)))
      (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
        (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          CWE.ErrorHandlingPolicyExamples.httpWarning)
        (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
          (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 2 (instOfNatNat 2))
            CWE.ErrorHandlingPolicyExamples.libraryFailure)
          (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
            (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 3 (instOfNatNat 3))
              CWE.ErrorHandlingPolicyExamples.libraryFailure)
            (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body))))));
let failed :=
  CWE.ErrorHandlingPolicyExamples.workflow source CWE.ErrorHandlingPolicyExamples.environment
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
      (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
        CWE.ErrorHandlingPolicyRuntime.Audience.remote)
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
    (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)));
And
  (@Eq (List (Prod Nat (List Nat))) failed.logs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 4 (instOfNatNat 4)) (@List.nil Nat)))
      (@List.nil (Prod Nat (List Nat)))))
  (And (@Eq (List Nat) failed.pending (@List.cons Nat (@OfNat.ofNat Nat 3 (instOfNatNat 3)) (@List.nil Nat)))
    (And
      (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure) failed.failure
        (@some CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.writerFull))
      (@Eq (List CWE.ErrorHandlingPolicyRuntime.Trace) failed.trace
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
          (CWE.ErrorHandlingPolicyRuntime.Trace.attempt (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@some CWE.ErrorHandlingPolicyRuntime.Input
              (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                CWE.ErrorHandlingPolicyRuntime.Audience.remote)))
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
            (CWE.ErrorHandlingPolicyRuntime.Trace.performed
              (CWE.ErrorHandlingPolicyExamples.execution CWE.ErrorHandlingPolicyRuntime.Protocol.http
                CWE.ErrorHandlingPolicyRuntime.Audience.remote))
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
              (CWE.ErrorHandlingPolicyRuntime.Trace.identified (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
                (CWE.ErrorHandlingPolicyRuntime.Trace.selected (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                  (@List.cons CWE.ErrorHandlingPolicyRuntime.Command
                    (CWE.ErrorHandlingPolicyRuntime.Command.log
                      ((CWE.InformationExposureRuntime.Expr.literal (@OfNat.ofNat Nat 4 (instOfNatNat 4))).append
                        (CWE.InformationExposureRuntime.Expr.literal (@OfNat.ofNat Nat 3 (instOfNatNat 3)))))
                    (@List.nil CWE.ErrorHandlingPolicyRuntime.Command)))
                (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
                  (CWE.ErrorHandlingPolicyRuntime.Trace.logged (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                    (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Nat 2 (instOfNatNat 2)))
                  (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
                    (CWE.ErrorHandlingPolicyRuntime.Trace.written
                      (CWE.ErrorHandlingPolicyRuntime.Sink.log (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
                      (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
                    (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
                      (CWE.ErrorHandlingPolicyRuntime.Trace.error CWE.ErrorHandlingPolicyRuntime.Failure.writerFull)
                      (@List.nil CWE.ErrorHandlingPolicyRuntime.Trace)))))))))))
) :=
CWE.ErrorHandlingPolicyExamples.last_log_writer_failure_has_no_fabricated_unterminated_error

theorem error_handling_policy_last_page_writer_failure_keeps_only_real_first_failure : (
let source :=
  let __src := CWE.ErrorHandlingPolicyExamples.code;
  CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
    (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
      (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Command CWE.ErrorHandlingPolicyRuntime.Command.page
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Command)))
      (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
        (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          CWE.ErrorHandlingPolicyExamples.httpWarning)
        (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
          (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 2 (instOfNatNat 2))
            CWE.ErrorHandlingPolicyExamples.libraryFailure)
          (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
            (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 3 (instOfNatNat 3))
              CWE.ErrorHandlingPolicyExamples.libraryFailure)
            (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body))))));
let failed :=
  CWE.ErrorHandlingPolicyExamples.workflow source
    (let __src := CWE.ErrorHandlingPolicyExamples.environment;
    CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
      (@some CWE.ErrorHandlingPolicyRuntime.Configuration
        (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee
          (CWE.ErrorHandlingPolicyRuntime.J2EEConfig.mk (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey))
            (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey))
            (@some CWE.ErrorHandlingPolicyRuntime.PageKey CWE.ErrorHandlingPolicyRuntime.PageKey.sensitive))))
      __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
      (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
        CWE.ErrorHandlingPolicyRuntime.Audience.remote)
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
    (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)));
And
  (@Eq (List (Prod Nat (List Nat))) failed.outputs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 3 (instOfNatNat 3)) (@List.nil Nat)))
      (@List.nil (Prod Nat (List Nat)))))
  (And (@Eq (List Nat) failed.pending (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7)) (@List.nil Nat)))
    (And
      (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure) failed.failure
        (@some CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.writerFull))
      (And
        (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response) failed.responses
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Response))
        (@Eq (List CWE.ErrorHandlingPolicyRuntime.Failure)
          (@List.filterMap CWE.ErrorHandlingPolicyRuntime.Trace CWE.ErrorHandlingPolicyRuntime.Failure
            (fun event =>
              CWE.ErrorHandlingPolicyExamples.last_page_writer_failure_keeps_only_real_first_failure.match_1
                (fun event => Option CWE.ErrorHandlingPolicyRuntime.Failure) event
                (fun reason => @some CWE.ErrorHandlingPolicyRuntime.Failure reason) fun x =>
                @none CWE.ErrorHandlingPolicyRuntime.Failure)
            failed.trace)
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.writerFull
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Failure))))))
) :=
CWE.ErrorHandlingPolicyExamples.last_page_writer_failure_keeps_only_real_first_failure

theorem error_handling_policy_truthful_status_excludes_392_and_actual_custom_page_excludes_756 : (
And
  (Not
    (@CWE.MissingReportOfErrorCondition Nat CWE.ErrorHandlingPolicyRuntime.Execution
      (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response)
      (CWE.ErrorHandlingPolicyRuntime.producerModel
        (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
          CWE.ErrorHandlingPolicyExamples.environment
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
  (Not
    (@CWE.MissingCustomErrorPage Nat CWE.ErrorHandlingPolicyRuntime.Execution
      (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response) CWE.ErrorHandlingPolicyRuntime.Audience
      (CWE.ErrorHandlingPolicyRuntime.pageModel
        (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
          CWE.ErrorHandlingPolicyExamples.environment
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
) :=
CWE.ErrorHandlingPolicyExamples.truthful_status_excludes_392_and_actual_custom_page_excludes_756

theorem error_handling_policy_truthful_library_return_excludes_392_without_consumer : (
Not
  (@CWE.MissingReportOfErrorCondition Nat CWE.ErrorHandlingPolicyRuntime.Execution
    (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response)
    (CWE.ErrorHandlingPolicyRuntime.producerModel
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
        CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.library
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
    (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
) :=
CWE.ErrorHandlingPolicyExamples.truthful_library_return_excludes_392_without_consumer

theorem error_handling_policy_known_missing_library_signal_is_distinct_from_unknown_status_evidence : (
And
  (@Eq (List CWE.ErrorHandlingPolicyRuntime.Envelope)
    (@List.map CWE.ErrorHandlingPolicyRuntime.Response CWE.ErrorHandlingPolicyRuntime.Envelope
      CWE.ErrorHandlingPolicyRuntime.Response.envelope
      (CWE.ErrorHandlingPolicyExamples.workflow
          (let __src := CWE.ErrorHandlingPolicyExamples.code;
          CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
            (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
              (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                CWE.ErrorHandlingPolicyExamples.httpFatal)
              (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                  CWE.ErrorHandlingPolicyExamples.httpWarning)
                (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                  (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                    CWE.ErrorHandlingPolicyExamples.logOnly)
                  (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                    (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 3 (instOfNatNat 3))
                      CWE.ErrorHandlingPolicyExamples.libraryFailure)
                    (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)))))))
          CWE.ErrorHandlingPolicyExamples.environment
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.library
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses)
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Envelope
      (CWE.ErrorHandlingPolicyRuntime.Envelope.mk (@none Nat) (@none Nat))
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Envelope)))
  (And
    (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
      (CWE.ErrorHandlingPolicyRuntime.signal CWE.ErrorHandlingPolicyExamples.environment
        (CWE.ErrorHandlingPolicyRuntime.Envelope.mk (@none Nat) (@none Nat)))
      (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure Bool false))
    (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
      (CWE.ErrorHandlingPolicyRuntime.signal CWE.ErrorHandlingPolicyExamples.unknownMeaning
        (CWE.ErrorHandlingPolicyRuntime.Envelope.mk (@some Nat (@OfNat.ofNat Nat 200 (instOfNatNat 200))) (@none Nat)))
      (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure Bool
        CWE.ErrorHandlingPolicyRuntime.Failure.unknownStatusMeaning)))
) :=
CWE.ErrorHandlingPolicyExamples.known_missing_library_signal_is_distinct_from_unknown_status_evidence

theorem error_handling_policy_actual_success_cannot_supply_an_encountered_error : (
Not
  (@CWE.MissingReportOfErrorCondition Nat CWE.ErrorHandlingPolicyRuntime.Execution
    (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response)
    (CWE.ErrorHandlingPolicyRuntime.producerModel
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
        CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyRuntime.Input.invoke
            (CWE.ErrorHandlingPolicyRuntime.CallInput.divide CWE.ErrorMessageProvenanceRuntime.Argument.one
              CWE.ErrorMessageProvenanceRuntime.Argument.one)
            CWE.ErrorHandlingPolicyRuntime.Protocol.http CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
    (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
) :=
CWE.ErrorHandlingPolicyExamples.actual_success_cannot_supply_an_encountered_error

theorem error_handling_policy_actual_error_without_completed_return_is_not_missing_report_evidence : (
Not
  (@CWE.MissingReportOfErrorCondition Nat CWE.ErrorHandlingPolicyRuntime.Execution
    (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response)
    (CWE.ErrorHandlingPolicyRuntime.producerModel
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
        CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)))))
    (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
) :=
CWE.ErrorHandlingPolicyExamples.actual_error_without_completed_return_is_not_missing_report_evidence

theorem error_handling_policy_unknown_meaning_keeps_actual_committed_reply_and_explicit_error : (
And
  (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
        CWE.ErrorHandlingPolicyExamples.unknownMeaning
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Response CWE.ErrorHandlingPolicyExamples.loggedSuccess
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
  (And
    (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
      (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
          CWE.ErrorHandlingPolicyExamples.unknownMeaning
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).failure
      (@some CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.unknownStatusMeaning))
    (And
      (@Eq (List CWE.ErrorHandlingPolicyRuntime.Trace)
        (@List.drop CWE.ErrorHandlingPolicyRuntime.Trace (@OfNat.ofNat Nat 6 (instOfNatNat 6))
          (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
              CWE.ErrorHandlingPolicyExamples.unknownMeaning
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
                (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                  CWE.ErrorHandlingPolicyRuntime.Audience.remote)
                (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).trace)
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
          (CWE.ErrorHandlingPolicyRuntime.Trace.returned CWE.ErrorHandlingPolicyExamples.loggedSuccess)
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
            (CWE.ErrorHandlingPolicyRuntime.Trace.error CWE.ErrorHandlingPolicyRuntime.Failure.unknownStatusMeaning)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Trace))))
      (@Eq (Option Bool)
        (CWE.ErrorHandlingPolicyRuntime.historicalSignal
          (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.badCode
            CWE.ErrorHandlingPolicyExamples.unknownMeaning
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
              (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                CWE.ErrorHandlingPolicyRuntime.Audience.remote)
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30))))
          (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Response (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            CWE.ErrorHandlingPolicyExamples.loggedSuccess))
        (@none Bool))))
) :=
CWE.ErrorHandlingPolicyExamples.unknown_meaning_keeps_actual_committed_reply_and_explicit_error

theorem error_handling_policy_standardization_and_truthful_reporting_are_independent : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
    (@Except.map CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport Bool
      CWE.ErrorHandlingPolicyRuntime.standardized
      (CWE.ErrorHandlingPolicyRuntime.inspectCode CWE.ErrorHandlingPolicyExamples.badCode
        (let __src := CWE.ErrorHandlingPolicyExamples.environment;
        CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files
          (@some (List CWE.ErrorHandlingPolicyRuntime.Strategy)
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Strategy CWE.ErrorHandlingPolicyExamples.standardBadSignal
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Strategy)))
          __src.severity __src.configuration __src.pages __src.framework __src.initialStatus __src.statusMeaning
          __src.valueMeaning __src.access)))
    (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure Bool true))
  (And
    (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
      (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
          (let __src := CWE.ErrorHandlingPolicyExamples.environment;
          CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files
            (@some (List CWE.ErrorHandlingPolicyRuntime.Strategy)
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Strategy CWE.ErrorHandlingPolicyExamples.standardBadSignal
                (@List.nil CWE.ErrorHandlingPolicyRuntime.Strategy)))
            __src.severity __src.configuration __src.pages __src.framework __src.initialStatus __src.statusMeaning
            __src.valueMeaning __src.access)
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Response CWE.ErrorHandlingPolicyExamples.loggedSuccess
        (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
    (And
      (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
        (@Except.map CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport Bool
          CWE.ErrorHandlingPolicyRuntime.standardized
          (CWE.ErrorHandlingPolicyRuntime.inspectCode CWE.ErrorHandlingPolicyExamples.adHocCode
            CWE.ErrorHandlingPolicyExamples.environment))
        (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure Bool false))
      (@Eq (List CWE.ErrorHandlingPolicyRuntime.Envelope)
        (@List.map CWE.ErrorHandlingPolicyRuntime.Response CWE.ErrorHandlingPolicyRuntime.Envelope
          CWE.ErrorHandlingPolicyRuntime.Response.envelope
          (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.adHocCode
              CWE.ErrorHandlingPolicyExamples.environment
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
                (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                  CWE.ErrorHandlingPolicyRuntime.Audience.remote)
                (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses)
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Envelope
          (CWE.ErrorHandlingPolicyRuntime.Envelope.mk (@some Nat (@OfNat.ofNat Nat 500 (instOfNatNat 500))) (@none Nat))
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Envelope)))))
) :=
CWE.ErrorHandlingPolicyExamples.standardization_and_truthful_reporting_are_independent

theorem error_handling_policy_inline_templates_can_follow_the_same_real_standard : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
    (@Except.map CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport Bool
      CWE.ErrorHandlingPolicyRuntime.standardized
      (CWE.ErrorHandlingPolicyRuntime.inspectCode CWE.ErrorHandlingPolicyExamples.inlineCode
        CWE.ErrorHandlingPolicyExamples.environment))
    (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure Bool true))
  (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.inlineCode
        CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Response
      (CWE.ErrorHandlingPolicyExamples.pageResponse
        (CWE.ErrorHandlingPolicyRuntime.Factory.developer CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)
        (@List.cons Nat (@OfNat.ofNat Nat 3 (instOfNatNat 3)) (@List.nil Nat))
        CWE.ErrorHandlingPolicyRuntime.Audience.remote)
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
) :=
CWE.ErrorHandlingPolicyExamples.inline_templates_can_follow_the_same_real_standard

theorem error_handling_policy_compliant_standard_excludes_544_without_requiring_shared_helper : (
Not
  (@CWE.MissingStandardizedErrorHandling (Prod Nat CWE.ErrorHandlingPolicyRuntime.CodeReport)
    CWE.ErrorHandlingPolicyRuntime.Strategy
    (CWE.ErrorHandlingPolicyRuntime.standardModel
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
        CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectCode
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
    (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.CodeReport (@OfNat.ofNat Nat 0 (instOfNatNat 0))
      CWE.ErrorHandlingPolicyExamples.goodReport))
) :=
CWE.ErrorHandlingPolicyExamples.compliant_standard_excludes_544_without_requiring_shared_helper

theorem error_handling_policy_unexercised_changed_handler_is_still_in_the_code_wide_check : (
let source :=
  let __src := CWE.ErrorHandlingPolicyExamples.code;
  CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
    (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
      (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        CWE.ErrorHandlingPolicyExamples.httpFatal)
      (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
        (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          CWE.ErrorHandlingPolicyExamples.httpWarning)
        (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
          (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 2 (instOfNatNat 2))
            CWE.ErrorHandlingPolicyExamples.libraryFailure)
          (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
            (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 3 (instOfNatNat 3))
              CWE.ErrorHandlingPolicyExamples.logOnly)
            (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body))))));
And
  (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
    (CWE.ErrorHandlingPolicyExamples.workflow source CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Response
      (CWE.ErrorHandlingPolicyExamples.pageResponse
        (CWE.ErrorHandlingPolicyRuntime.Factory.developer CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)
        (@List.cons Nat (@OfNat.ofNat Nat 3 (instOfNatNat 3)) (@List.nil Nat))
        CWE.ErrorHandlingPolicyRuntime.Audience.remote)
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
    (@Except.map CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport Bool
      CWE.ErrorHandlingPolicyRuntime.standardized
      (CWE.ErrorHandlingPolicyRuntime.inspectCode source CWE.ErrorHandlingPolicyExamples.environment))
    (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure Bool false))
) :=
CWE.ErrorHandlingPolicyExamples.unexercised_changed_handler_is_still_in_the_code_wide_check

theorem error_handling_policy_missing_and_equal_duplicate_strategy_evidence_are_errors : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport)
    (CWE.ErrorHandlingPolicyRuntime.inspectCode CWE.ErrorHandlingPolicyExamples.code
      (let __src := CWE.ErrorHandlingPolicyExamples.environment;
      CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files (@none (List CWE.ErrorHandlingPolicyRuntime.Strategy))
        __src.severity __src.configuration __src.pages __src.framework __src.initialStatus __src.statusMeaning
        __src.valueMeaning __src.access))
    (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport
      CWE.ErrorHandlingPolicyRuntime.Failure.unknownStrategies))
  (And
    (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport)
      (CWE.ErrorHandlingPolicyRuntime.inspectCode CWE.ErrorHandlingPolicyExamples.code
        (let __src := CWE.ErrorHandlingPolicyExamples.environment;
        CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files
          (@some (List CWE.ErrorHandlingPolicyRuntime.Strategy)
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Strategy CWE.ErrorHandlingPolicyExamples.strategy
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Strategy CWE.ErrorHandlingPolicyExamples.strategy
                (@List.nil CWE.ErrorHandlingPolicyRuntime.Strategy))))
          __src.severity __src.configuration __src.pages __src.framework __src.initialStatus __src.statusMeaning
          __src.valueMeaning __src.access))
      (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport
        CWE.ErrorHandlingPolicyRuntime.Failure.ambiguousStrategy))
    (And
      (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport)
        (CWE.ErrorHandlingPolicyRuntime.inspectCode CWE.ErrorHandlingPolicyExamples.code
          (let __src := CWE.ErrorHandlingPolicyExamples.environment;
          CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies
            (@some (List (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Severity))
              (@List.cons (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Severity)
                (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Severity
                  CWE.ErrorHandlingPolicyRuntime.Site.calculation CWE.ErrorHandlingPolicyRuntime.Severity.fatal)
                (@List.cons (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Severity)
                  (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Severity
                    CWE.ErrorHandlingPolicyRuntime.Site.calculation CWE.ErrorHandlingPolicyRuntime.Severity.fatal)
                  (@List.cons (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Severity)
                    (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Severity
                      CWE.ErrorHandlingPolicyRuntime.Site.document CWE.ErrorHandlingPolicyRuntime.Severity.recoverable)
                    (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Severity))))))
            __src.configuration __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning
            __src.access))
        (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport
          CWE.ErrorHandlingPolicyRuntime.Failure.ambiguousSeverity))
      (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport)
        (CWE.ErrorHandlingPolicyRuntime.inspectCode
          (let __src := CWE.ErrorHandlingPolicyExamples.code;
          CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
            (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
              (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                CWE.ErrorHandlingPolicyExamples.httpFatal)
              CWE.ErrorHandlingPolicyExamples.code.definitions))
          CWE.ErrorHandlingPolicyExamples.environment)
        (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport
          CWE.ErrorHandlingPolicyRuntime.Failure.ambiguousDefinition))))
) :=
CWE.ErrorHandlingPolicyExamples.missing_and_equal_duplicate_strategy_evidence_are_errors

theorem error_handling_policy_status_exception_and_last_chance_mappings_have_actual_selection_semantics : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Factory)
    (CWE.ErrorHandlingPolicyRuntime.selectPage
      (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.bothStatuses)
      CWE.ErrorHandlingPolicyRuntime.Audience.remote CWE.ErrorHandlingPolicyRuntime.ErrorCase.runtime)
    (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Factory
      (CWE.ErrorHandlingPolicyRuntime.Factory.developer CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)))
  (And
    (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Factory)
      (CWE.ErrorHandlingPolicyRuntime.selectPage
        (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee
          (CWE.ErrorHandlingPolicyRuntime.J2EEConfig.mk
            (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey)
              (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.PageKey (@OfNat.ofNat Nat 500 (instOfNatNat 500))
                CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)
              (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey)))
            (@List.cons (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey)
              (@Prod.mk CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey
                CWE.ErrorHandlingPolicyRuntime.ErrorCase.runtime CWE.ErrorHandlingPolicyRuntime.PageKey.sensitive)
              (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey)))
            (@some CWE.ErrorHandlingPolicyRuntime.PageKey CWE.ErrorHandlingPolicyRuntime.PageKey.unknown)))
        CWE.ErrorHandlingPolicyRuntime.Audience.remote CWE.ErrorHandlingPolicyRuntime.ErrorCase.runtime)
      (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Factory
        (CWE.ErrorHandlingPolicyRuntime.Factory.developer CWE.ErrorHandlingPolicyRuntime.PageKey.sensitive)))
    (And
      (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Factory)
        (CWE.ErrorHandlingPolicyRuntime.selectPage
          (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.allCustom)
          CWE.ErrorHandlingPolicyRuntime.Audience.remote CWE.ErrorHandlingPolicyRuntime.ErrorCase.notFound)
        (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Factory
          (CWE.ErrorHandlingPolicyRuntime.Factory.developer CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)))
      (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure (List (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool)))
        (@Except.map CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CoverageReport
          (List (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool))
          CWE.ErrorHandlingPolicyRuntime.CoverageReport.coverage
          (CWE.ErrorHandlingPolicyRuntime.inspectCoverage
            (let __src := CWE.ErrorHandlingPolicyExamples.environment;
            CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
              (@some CWE.ErrorHandlingPolicyRuntime.Configuration
                (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee CWE.ErrorHandlingPolicyExamples.bothStatuses))
              __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)))
        (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure (List (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool))
          (@List.cons (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool)
            (@Prod.mk CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool CWE.ErrorHandlingPolicyRuntime.ErrorCase.runtime
              true)
            (@List.cons (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool)
              (@Prod.mk CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool CWE.ErrorHandlingPolicyRuntime.ErrorCase.notFound
                true)
              (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool))))))))
) :=
CWE.ErrorHandlingPolicyExamples.status_exception_and_last_chance_mappings_have_actual_selection_semantics

theorem error_handling_policy_coverage_checks_only_actual_selected_page_definitions_and_explicit_domain : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CoverageReport)
    (CWE.ErrorHandlingPolicyRuntime.inspectCoverage
      (let __src := CWE.ErrorHandlingPolicyExamples.environment;
      CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
        (@some CWE.ErrorHandlingPolicyRuntime.Configuration
          (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee
            (CWE.ErrorHandlingPolicyRuntime.J2EEConfig.mk
              (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey)
                (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.PageKey (@OfNat.ofNat Nat 404 (instOfNatNat 404))
                  CWE.ErrorHandlingPolicyRuntime.PageKey.unknown)
                (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey)))
              (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey))
              (@none CWE.ErrorHandlingPolicyRuntime.PageKey))))
        __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access))
    (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CoverageReport
      CWE.ErrorHandlingPolicyRuntime.Failure.unknownPage))
  (And
    (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure (List (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool)))
      (@Except.map CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CoverageReport
        (List (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool))
        CWE.ErrorHandlingPolicyRuntime.CoverageReport.coverage
        (CWE.ErrorHandlingPolicyRuntime.inspectCoverage
          (let __src := CWE.ErrorHandlingPolicyExamples.environment;
          CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
            (@some CWE.ErrorHandlingPolicyRuntime.Configuration
              (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee
                (CWE.ErrorHandlingPolicyRuntime.J2EEConfig.mk
                  (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey)
                    (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.PageKey (@OfNat.ofNat Nat 401 (instOfNatNat 401))
                      CWE.ErrorHandlingPolicyRuntime.PageKey.unknown)
                    (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey)))
                  (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey))
                  (@some CWE.ErrorHandlingPolicyRuntime.PageKey CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary))))
            __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)))
      (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure (List (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool))
        (@List.cons (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool)
          (@Prod.mk CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool CWE.ErrorHandlingPolicyRuntime.ErrorCase.runtime true)
          (@List.cons (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool)
            (@Prod.mk CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool CWE.ErrorHandlingPolicyRuntime.ErrorCase.notFound
              true)
            (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase Bool))))))
    (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CoverageReport)
      (CWE.ErrorHandlingPolicyRuntime.inspectCoverage
        (let __src := CWE.ErrorHandlingPolicyExamples.environment;
        CWE.ErrorHandlingPolicyRuntime.Environment.mk
          (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.FileKey CWE.ErrorMessageProvenanceRuntime.File)
            (@Prod.mk CWE.ErrorMessageProvenanceRuntime.FileKey CWE.ErrorMessageProvenanceRuntime.File
              CWE.ErrorMessageProvenanceRuntime.FileKey.present
              (CWE.ErrorMessageProvenanceRuntime.File.mk (@OfNat.ofNat Nat 20 (instOfNatNat 20)) true))
            CWE.ErrorHandlingPolicyExamples.environment.files)
          __src.strategies __src.severity __src.configuration __src.pages __src.framework __src.initialStatus
          __src.statusMeaning __src.valueMeaning __src.access))
      (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CoverageReport
        CWE.ErrorHandlingPolicyRuntime.Failure.ambiguousFile)))
) :=
CWE.ErrorHandlingPolicyExamples.coverage_checks_only_actual_selected_page_definitions_and_explicit_domain

theorem error_handling_policy_equal_duplicate_configuration_mapping_is_not_silently_accepted : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.ConfigurationReport)
    (CWE.ErrorHandlingPolicyRuntime.inspectConfiguration
      (let __src := CWE.ErrorHandlingPolicyExamples.environment;
      CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
        (@some CWE.ErrorHandlingPolicyRuntime.Configuration
          (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee
            (CWE.ErrorHandlingPolicyRuntime.J2EEConfig.mk
              (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey)
                (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.PageKey (@OfNat.ofNat Nat 404 (instOfNatNat 404))
                  CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)
                (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey)
                  (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.PageKey (@OfNat.ofNat Nat 404 (instOfNatNat 404))
                    CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)
                  (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey))))
              (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey))
              (@none CWE.ErrorHandlingPolicyRuntime.PageKey))))
        __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access))
    (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.ConfigurationReport
      CWE.ErrorHandlingPolicyRuntime.Failure.ambiguousStatusMapping))
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.ConfigurationReport)
    (CWE.ErrorHandlingPolicyRuntime.inspectConfiguration
      (let __src := CWE.ErrorHandlingPolicyExamples.environment;
      CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
        (@some CWE.ErrorHandlingPolicyRuntime.Configuration
          (CWE.ErrorHandlingPolicyRuntime.Configuration.j2ee
            (CWE.ErrorHandlingPolicyRuntime.J2EEConfig.mk (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.PageKey))
              (@List.cons (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey)
                (@Prod.mk CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey
                  CWE.ErrorHandlingPolicyRuntime.ErrorCase.runtime CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)
                (@List.cons (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey)
                  (@Prod.mk CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey
                    CWE.ErrorHandlingPolicyRuntime.ErrorCase.runtime CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)
                  (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.ErrorCase CWE.ErrorHandlingPolicyRuntime.PageKey))))
              (@none CWE.ErrorHandlingPolicyRuntime.PageKey))))
        __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access))
    (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.ConfigurationReport
      CWE.ErrorHandlingPolicyRuntime.Failure.ambiguousExceptionMapping))
) :=
CWE.ErrorHandlingPolicyExamples.equal_duplicate_configuration_mapping_is_not_silently_accepted

theorem error_handling_policy_aspnet_off_is_configuration_12_without_any_error_request : (
@CWE.ASPNETMissingCustomErrorPage
  (Prod Nat CWE.ErrorHandlingPolicyRuntime.ConfigurationReport) CWE.ErrorHandlingPolicyRuntime.Audience
  (CWE.ErrorHandlingPolicyRuntime.aspNetModel
    (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
      (CWE.ErrorHandlingPolicyExamples.configurationOnly
        (CWE.ErrorHandlingPolicyRuntime.Configuration.aspNet CWE.ErrorHandlingPolicyRuntime.Mode.off
          (@none CWE.ErrorHandlingPolicyRuntime.PageKey)))
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectConfiguration
        (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
      (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
  (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.ConfigurationReport (@OfNat.ofNat Nat 0 (instOfNatNat 0))
    (CWE.ErrorHandlingPolicyExamples.aspReport CWE.ErrorHandlingPolicyRuntime.Mode.off))
) :=
CWE.ErrorHandlingPolicyExamples.aspnet_off_is_configuration_12_without_any_error_request

theorem error_handling_policy_aspnet_on_and_remote_only_exclude_12_for_relevant_remote_audience : (
∀
  (mode : CWE.ErrorHandlingPolicyRuntime.Mode),
  @Membership.mem CWE.ErrorHandlingPolicyRuntime.Mode (List CWE.ErrorHandlingPolicyRuntime.Mode)
      (@List.instMembership CWE.ErrorHandlingPolicyRuntime.Mode)
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Mode CWE.ErrorHandlingPolicyRuntime.Mode.on
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Mode CWE.ErrorHandlingPolicyRuntime.Mode.remoteOnly
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Mode)))
      mode →
    Not
      (@CWE.ASPNETMissingCustomErrorPage (Prod Nat CWE.ErrorHandlingPolicyRuntime.ConfigurationReport)
        CWE.ErrorHandlingPolicyRuntime.Audience
        (CWE.ErrorHandlingPolicyRuntime.aspNetModel
          (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
            (CWE.ErrorHandlingPolicyExamples.configurationOnly
              (CWE.ErrorHandlingPolicyRuntime.Configuration.aspNet mode (@none CWE.ErrorHandlingPolicyRuntime.PageKey)))
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectConfiguration
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
        (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.ConfigurationReport (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (CWE.ErrorHandlingPolicyExamples.aspReport mode)))
) :=
CWE.ErrorHandlingPolicyExamples.aspnet_on_and_remote_only_exclude_12_for_relevant_remote_audience

theorem error_handling_policy_custom_sensitive_response_is_custom_even_with_actual_sensitive_content : (
And
  (@Eq (List (Prod Nat (List Nat)))
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
        CWE.ErrorHandlingPolicyExamples.sensitiveCustom
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).outputs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 3 (instOfNatNat 3))
          (@List.cons Nat (@OfNat.ofNat Nat 7 (instOfNatNat 7)) (@List.nil Nat))))
      (@List.nil (Prod Nat (List Nat)))))
  (Not
    (@CWE.MissingCustomErrorPage Nat CWE.ErrorHandlingPolicyRuntime.Execution
      (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response) CWE.ErrorHandlingPolicyRuntime.Audience
      (CWE.ErrorHandlingPolicyRuntime.pageModel
        (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
          CWE.ErrorHandlingPolicyExamples.sensitiveCustom
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
) :=
CWE.ErrorHandlingPolicyExamples.custom_sensitive_response_is_custom_even_with_actual_sensitive_content

theorem error_handling_policy_nonsensitive_framework_default_still_establishes_756_without_read : (
And
  (@CWE.MissingCustomErrorPage Nat CWE.ErrorHandlingPolicyRuntime.Execution
    (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response) CWE.ErrorHandlingPolicyRuntime.Audience
    (CWE.ErrorHandlingPolicyRuntime.pageModel
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
        CWE.ErrorHandlingPolicyExamples.harmlessDefault
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
    (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
  (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
        CWE.ErrorHandlingPolicyExamples.harmlessDefault
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).readings
    (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
      (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        CWE.InformationExposureRuntime.Reading.notRequested)
      (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
) :=
CWE.ErrorHandlingPolicyExamples.nonsensitive_framework_default_still_establishes_756_without_read

theorem error_handling_policy_restricted_remote_framework_response_excludes_756 : (
Not
  (@CWE.MissingCustomErrorPage Nat CWE.ErrorHandlingPolicyRuntime.Execution
    (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response) CWE.ErrorHandlingPolicyRuntime.Audience
    (CWE.ErrorHandlingPolicyRuntime.pageModel
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
        (let __src := CWE.ErrorHandlingPolicyExamples.environment;
        CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
          (@some CWE.ErrorHandlingPolicyRuntime.Configuration
            (CWE.ErrorHandlingPolicyRuntime.Configuration.aspNet CWE.ErrorHandlingPolicyRuntime.Mode.remoteOnly
              (@none CWE.ErrorHandlingPolicyRuntime.PageKey)))
          __src.pages __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
    (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
) :=
CWE.ErrorHandlingPolicyExamples.restricted_remote_framework_response_excludes_756

theorem error_handling_policy_unknown_and_unsupported_inputs_preserve_exact_error_logs : (
And
  (@Eq (List CWE.ErrorHandlingPolicyRuntime.Trace)
    (CWE.ErrorHandlingPolicyRuntime.evaluate CWE.ErrorHandlingPolicyExamples.code
        (@none CWE.ErrorHandlingPolicyRuntime.Environment)
        (CWE.ErrorHandlingPolicyExamples.request
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote))
        (CWE.ErrorHandlingPolicyRuntime.initial (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30))))).trace
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
      (CWE.ErrorHandlingPolicyRuntime.Trace.attempt (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        (@some CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)))
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
        (CWE.ErrorHandlingPolicyRuntime.Trace.error CWE.ErrorHandlingPolicyRuntime.Failure.unknownEnvironment)
        (@List.nil CWE.ErrorHandlingPolicyRuntime.Trace))))
  (And
    (@Eq (List CWE.ErrorHandlingPolicyRuntime.Trace)
      (CWE.ErrorHandlingPolicyRuntime.evaluate CWE.ErrorHandlingPolicyExamples.code
          (@some CWE.ErrorHandlingPolicyRuntime.Environment CWE.ErrorHandlingPolicyExamples.environment)
          (let __src :=
            CWE.ErrorHandlingPolicyExamples.request
              (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                CWE.ErrorHandlingPolicyRuntime.Audience.remote);
          CWE.ErrorHandlingPolicyRuntime.Request.mk __src.occurrence (@none CWE.ErrorHandlingPolicyRuntime.Input)
            __src.observer __src.publication)
          (CWE.ErrorHandlingPolicyRuntime.initial (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30))))).trace
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
        (CWE.ErrorHandlingPolicyRuntime.Trace.attempt (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@none CWE.ErrorHandlingPolicyRuntime.Input))
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
          (CWE.ErrorHandlingPolicyRuntime.Trace.error CWE.ErrorHandlingPolicyRuntime.Failure.unknownInput)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Trace))))
    (And
      (@Eq (List CWE.ErrorHandlingPolicyRuntime.Trace)
        (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
            CWE.ErrorHandlingPolicyExamples.environment
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.unsupported
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).trace
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
          (CWE.ErrorHandlingPolicyRuntime.Trace.attempt (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (@some CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.unsupported))
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
            (CWE.ErrorHandlingPolicyRuntime.Trace.error CWE.ErrorHandlingPolicyRuntime.Failure.unsupported)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Trace))))
      (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
        (CWE.ErrorHandlingPolicyExamples.workflow
            (let __src := CWE.ErrorHandlingPolicyExamples.code;
            CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
              (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                  (@List.cons CWE.ErrorHandlingPolicyRuntime.Command
                    (CWE.ErrorHandlingPolicyRuntime.Command.value (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
                    (@List.cons CWE.ErrorHandlingPolicyRuntime.Command CWE.ErrorHandlingPolicyRuntime.Command.finish
                      (@List.nil CWE.ErrorHandlingPolicyRuntime.Command))))
                (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                  (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                    CWE.ErrorHandlingPolicyExamples.httpWarning)
                  (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                    (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                      CWE.ErrorHandlingPolicyExamples.libraryFailure)
                    (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                      (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 3 (instOfNatNat 3))
                        CWE.ErrorHandlingPolicyExamples.libraryFailure)
                      (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)))))))
            CWE.ErrorHandlingPolicyExamples.environment
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
              (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                CWE.ErrorHandlingPolicyRuntime.Audience.remote)
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).failure
        (@some CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.unsupportedProtocol))))
) :=
CWE.ErrorHandlingPolicyExamples.unknown_and_unsupported_inputs_preserve_exact_error_logs

theorem error_handling_policy_first_failure_secondary_errors_and_every_ordered_audit_are_retained : (
let first :=
  CWE.ErrorHandlingPolicyRuntime.fail
    (CWE.ErrorHandlingPolicyRuntime.initial (@some Nat (@OfNat.ofNat Nat 2 (instOfNatNat 2))))
    CWE.ErrorHandlingPolicyRuntime.Failure.writerFull;
let second := CWE.ErrorHandlingPolicyRuntime.fail first CWE.ErrorHandlingPolicyRuntime.Failure.unknownInput;
And
  (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure) second.failure
    (@some CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.writerFull))
  (And
    (@Eq (List CWE.ErrorHandlingPolicyRuntime.Trace) second.trace
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
        (CWE.ErrorHandlingPolicyRuntime.Trace.error CWE.ErrorHandlingPolicyRuntime.Failure.writerFull)
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Trace
          (CWE.ErrorHandlingPolicyRuntime.Trace.error CWE.ErrorHandlingPolicyRuntime.Failure.unknownInput)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Trace))))
    (@Eq (List CWE.ErrorHandlingPolicyRuntime.SummaryEvent) (CWE.ErrorHandlingPolicyRuntime.summary second).trace
      (@List.cons CWE.ErrorHandlingPolicyRuntime.SummaryEvent
        (CWE.ErrorHandlingPolicyRuntime.SummaryEvent.error CWE.ErrorHandlingPolicyRuntime.Failure.writerFull)
        (@List.cons CWE.ErrorHandlingPolicyRuntime.SummaryEvent
          (CWE.ErrorHandlingPolicyRuntime.SummaryEvent.error CWE.ErrorHandlingPolicyRuntime.Failure.unknownInput)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.SummaryEvent)))))
) :=
CWE.ErrorHandlingPolicyExamples.first_failure_secondary_errors_and_every_ordered_audit_are_retained

theorem error_handling_policy_every_fresh_actual_call_appends_complete_redacted_summary : (
∀
  (source : CWE.ErrorHandlingPolicyRuntime.Code) (available : Option CWE.ErrorHandlingPolicyRuntime.Environment)
  (item : CWE.ErrorHandlingPolicyRuntime.Request) (state : CWE.ErrorHandlingPolicyRuntime.Machine)
  (history : List CWE.ErrorHandlingPolicyRuntime.Audit),
  @Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure) state.failure (@none CWE.ErrorHandlingPolicyRuntime.Failure) →
    @Eq (Prod CWE.ErrorHandlingPolicyRuntime.Machine (List CWE.ErrorHandlingPolicyRuntime.Audit))
      (CWE.ErrorHandlingPolicyRuntime.execute (CWE.ErrorHandlingPolicyRuntime.evaluate source) available item state
        history)
      (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Machine (List CWE.ErrorHandlingPolicyRuntime.Audit)
        (CWE.ErrorHandlingPolicyRuntime.evaluate source available item state)
        (@HAppend.hAppend (List CWE.ErrorHandlingPolicyRuntime.Audit) (List CWE.ErrorHandlingPolicyRuntime.Audit)
          (List CWE.ErrorHandlingPolicyRuntime.Audit)
          (@instHAppendOfAppend (List CWE.ErrorHandlingPolicyRuntime.Audit)
            (@List.instAppend CWE.ErrorHandlingPolicyRuntime.Audit))
          history
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Audit
            (@CWE.AuditedEvaluation.Audit.mk CWE.ErrorHandlingPolicyRuntime.Summary item.occurrence
              (CWE.ErrorHandlingPolicyRuntime.summary
                (CWE.ErrorHandlingPolicyRuntime.evaluate source available item state)))
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Audit))))
) :=
CWE.ErrorHandlingPolicyExamples.every_fresh_actual_call_appends_complete_redacted_summary

theorem error_handling_policy_stopped_calls_preserve_state_and_history_before_inspecting_new_input : (
∀
  (source : CWE.ErrorHandlingPolicyRuntime.Code) (available : Option CWE.ErrorHandlingPolicyRuntime.Environment)
  (item : CWE.ErrorHandlingPolicyRuntime.Request) (state : CWE.ErrorHandlingPolicyRuntime.Machine)
  (history : List CWE.ErrorHandlingPolicyRuntime.Audit) (reason : CWE.ErrorHandlingPolicyRuntime.Failure),
  @Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure) state.failure
      (@some CWE.ErrorHandlingPolicyRuntime.Failure reason) →
    @Eq (Prod CWE.ErrorHandlingPolicyRuntime.Machine (List CWE.ErrorHandlingPolicyRuntime.Audit))
      (CWE.ErrorHandlingPolicyRuntime.execute (CWE.ErrorHandlingPolicyRuntime.evaluate source) available item state
        history)
      (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Machine (List CWE.ErrorHandlingPolicyRuntime.Audit) state history)
) :=
CWE.ErrorHandlingPolicyExamples.stopped_calls_preserve_state_and_history_before_inspecting_new_input

theorem error_handling_policy_forged_response_without_actual_execution_never_becomes_model_evidence : (
And
  (Not
    (CWE.ErrorHandlingPolicyRuntime.producedResponse
      (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
        CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectConfiguration
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30))))
      (@OfNat.ofNat Nat 0 (instOfNatNat 0)) CWE.ErrorHandlingPolicyExamples.loggedSuccess))
  (And
    (Not
      (CWE.ErrorHandlingPolicyRuntime.producedExecution
        (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
          CWE.ErrorHandlingPolicyExamples.environment
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input CWE.ErrorHandlingPolicyRuntime.Input.inspectConfiguration
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30))))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (CWE.ErrorHandlingPolicyExamples.execution CWE.ErrorHandlingPolicyRuntime.Protocol.http
          CWE.ErrorHandlingPolicyRuntime.Audience.remote)))
    (Not
      (CWE.ErrorHandlingPolicyRuntime.producedResponse
        (CWE.ErrorHandlingPolicyExamples.captured CWE.ErrorHandlingPolicyExamples.code
          CWE.ErrorHandlingPolicyExamples.environment
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30))))
        (@OfNat.ofNat Nat 1 (instOfNatNat 1))
        (CWE.ErrorHandlingPolicyExamples.pageResponse
          (CWE.ErrorHandlingPolicyRuntime.Factory.developer CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)
          (@List.cons Nat (@OfNat.ofNat Nat 3 (instOfNatNat 3)) (@List.nil Nat))
          CWE.ErrorHandlingPolicyRuntime.Audience.remote))))
) :=
CWE.ErrorHandlingPolicyExamples.forged_response_without_actual_execution_never_becomes_model_evidence

theorem error_handling_policy_actual_call_domain_covers_every_supported_call_and_unknown_is_rejected : (
And
  (∀ (input : CWE.ErrorHandlingPolicyRuntime.CallInput),
    Or
      (@Membership.mem CWE.ErrorHandlingPolicyRuntime.CallInput (List CWE.ErrorHandlingPolicyRuntime.CallInput)
        (@List.instMembership CWE.ErrorHandlingPolicyRuntime.CallInput) CWE.ErrorHandlingPolicyRuntime.domain input)
      (@Eq CWE.ErrorHandlingPolicyRuntime.CallInput input
        (CWE.ErrorHandlingPolicyRuntime.CallInput.file CWE.ErrorMessageProvenanceRuntime.FileKey.unknown)))
  (@Eq
    (Except CWE.ErrorHandlingPolicyRuntime.Failure
      (Prod (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result))
    (CWE.ErrorHandlingPolicyRuntime.perform
      (CWE.ErrorHandlingPolicyRuntime.CallInput.file CWE.ErrorMessageProvenanceRuntime.FileKey.unknown)
      (let __src := CWE.ErrorHandlingPolicyExamples.environment;
      CWE.ErrorHandlingPolicyRuntime.Environment.mk
        (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.FileKey CWE.ErrorMessageProvenanceRuntime.File)
          (@Prod.mk CWE.ErrorMessageProvenanceRuntime.FileKey CWE.ErrorMessageProvenanceRuntime.File
            CWE.ErrorMessageProvenanceRuntime.FileKey.unknown
            (CWE.ErrorMessageProvenanceRuntime.File.mk (@OfNat.ofNat Nat 22 (instOfNatNat 22)) false))
          CWE.ErrorHandlingPolicyExamples.environment.files)
        __src.strategies __src.severity __src.configuration __src.pages __src.framework __src.initialStatus
        __src.statusMeaning __src.valueMeaning __src.access))
    (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure
      (Prod (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result)
      CWE.ErrorHandlingPolicyRuntime.Failure.unknownFile))
) :=
CWE.ErrorHandlingPolicyExamples.actual_call_domain_covers_every_supported_call_and_unknown_is_rejected

theorem error_handling_policy_complete_handling_scope_covers_every_typed_site_protocol : (
∀
  (place : CWE.ErrorHandlingPolicyRuntime.Site) (protocol : CWE.ErrorHandlingPolicyRuntime.Protocol),
  @Membership.mem (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Protocol)
    (List (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Protocol))
    (@List.instMembership (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Protocol))
    CWE.ErrorHandlingPolicyRuntime.sites
    (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Protocol place protocol)
) :=
CWE.ErrorHandlingPolicyExamples.complete_handling_scope_covers_every_typed_site_protocol

theorem error_handling_policy_file_errors_come_from_actual_host_file_outcomes : (
And
  (@Eq
    (Except CWE.ErrorHandlingPolicyRuntime.Failure
      (Prod (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result))
    (CWE.ErrorHandlingPolicyRuntime.perform
      (CWE.ErrorHandlingPolicyRuntime.CallInput.file CWE.ErrorMessageProvenanceRuntime.FileKey.missing)
      CWE.ErrorHandlingPolicyExamples.environment)
    (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure
      (Prod (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result)
      (@Prod.mk (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result
        (@some CWE.ErrorMessageProvenanceRuntime.File
          (CWE.ErrorMessageProvenanceRuntime.File.mk (@OfNat.ofNat Nat 21 (instOfNatNat 21)) false))
        (CWE.ErrorMessageProvenanceRuntime.Result.missingFile (@OfNat.ofNat Nat 21 (instOfNatNat 21))))))
  (And
    (@Eq
      (Except CWE.ErrorHandlingPolicyRuntime.Failure
        (Prod (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result))
      (CWE.ErrorHandlingPolicyRuntime.perform
        (CWE.ErrorHandlingPolicyRuntime.CallInput.file CWE.ErrorMessageProvenanceRuntime.FileKey.present)
        CWE.ErrorHandlingPolicyExamples.environment)
      (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure
        (Prod (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result)
        (@Prod.mk (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result
          (@some CWE.ErrorMessageProvenanceRuntime.File
            (CWE.ErrorMessageProvenanceRuntime.File.mk (@OfNat.ofNat Nat 20 (instOfNatNat 20)) true))
          (CWE.ErrorMessageProvenanceRuntime.Result.value (@OfNat.ofNat Nat 1 (instOfNatNat 1))))))
    (@Eq
      (Except CWE.ErrorHandlingPolicyRuntime.Failure
        (Prod (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result))
      (CWE.ErrorHandlingPolicyRuntime.perform
        (CWE.ErrorHandlingPolicyRuntime.CallInput.divide CWE.ErrorMessageProvenanceRuntime.Argument.one
          CWE.ErrorMessageProvenanceRuntime.Argument.zero)
        CWE.ErrorHandlingPolicyExamples.environment)
      (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure
        (Prod (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result)
        (@Prod.mk (Option CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result
          (@none CWE.ErrorMessageProvenanceRuntime.File) CWE.ErrorMessageProvenanceRuntime.Result.divisionByZero))))
) :=
CWE.ErrorHandlingPolicyExamples.file_errors_come_from_actual_host_file_outcomes

theorem error_handling_policy_unknown_initial_status_and_equal_duplicate_signal_codes_are_explicit_errors : (
And
  (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
        (let __src := CWE.ErrorHandlingPolicyExamples.environment;
        CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity __src.configuration
          __src.pages __src.framework (@none Nat) __src.statusMeaning __src.valueMeaning __src.access)
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).failure
    (@some CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.unknownInitialStatus))
  (And
    (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
      (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
          (let __src := CWE.ErrorHandlingPolicyExamples.environment;
          CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity __src.configuration
            __src.pages __src.framework (@none Nat) __src.statusMeaning __src.valueMeaning __src.access)
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Response))
    (And
      (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
        (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
            (let __src := CWE.ErrorHandlingPolicyExamples.environment;
            CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
              __src.configuration __src.pages __src.framework __src.initialStatus
              (@some (List (Prod Nat Bool))
                (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 200 (instOfNatNat 200)) false)
                  (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 200 (instOfNatNat 200)) false)
                    (@List.nil (Prod Nat Bool)))))
              __src.valueMeaning __src.access)
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
              (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                CWE.ErrorHandlingPolicyRuntime.Audience.remote)
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).failure
        (@some CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.ambiguousStatusMeaning))
      (And
        (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
          (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
              (let __src := CWE.ErrorHandlingPolicyExamples.environment;
              CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
                __src.configuration __src.pages __src.framework __src.initialStatus
                (@some (List (Prod Nat Bool))
                  (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 200 (instOfNatNat 200)) false)
                    (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 200 (instOfNatNat 200)) false)
                      (@List.nil (Prod Nat Bool)))))
                __src.valueMeaning __src.access)
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
                (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                  CWE.ErrorHandlingPolicyRuntime.Audience.remote)
                (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Response CWE.ErrorHandlingPolicyExamples.loggedSuccess
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
        (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
          (CWE.ErrorHandlingPolicyRuntime.signal
            (let __src := CWE.ErrorHandlingPolicyExamples.environment;
            CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity
              __src.configuration __src.pages __src.framework __src.initialStatus __src.statusMeaning
              (@some (List (Prod Nat Bool))
                (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 1 (instOfNatNat 1)) true)
                  (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 1 (instOfNatNat 1)) true)
                    (@List.nil (Prod Nat Bool)))))
              __src.access)
            (CWE.ErrorHandlingPolicyRuntime.Envelope.mk (@none Nat) (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)))))
          (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure Bool
            CWE.ErrorHandlingPolicyRuntime.Failure.ambiguousValueMeaning)))))
) :=
CWE.ErrorHandlingPolicyExamples.unknown_initial_status_and_equal_duplicate_signal_codes_are_explicit_errors

theorem error_handling_policy_unknown_page_and_observer_retain_prior_logs_and_actual_committed_response : (
And
  (@Eq (List (Prod Nat (List Nat)))
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
        (let __src := CWE.ErrorHandlingPolicyExamples.environment;
        CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity __src.configuration
          (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.PageKey CWE.ErrorHandlingPolicyRuntime.Page)) __src.framework
          __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).logs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 4 (instOfNatNat 4)) (@List.nil Nat)))
      (@List.nil (Prod Nat (List Nat)))))
  (And
    (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
      (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
          (let __src := CWE.ErrorHandlingPolicyExamples.environment;
          CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files __src.strategies __src.severity __src.configuration
            (@List.nil (Prod CWE.ErrorHandlingPolicyRuntime.PageKey CWE.ErrorHandlingPolicyRuntime.Page))
            __src.framework __src.initialStatus __src.statusMeaning __src.valueMeaning __src.access)
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).failure
      (@some CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.unknownPage))
    (And
      (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
        (CWE.ErrorHandlingPolicyRuntime.evaluate CWE.ErrorHandlingPolicyExamples.code
            (@some CWE.ErrorHandlingPolicyRuntime.Environment CWE.ErrorHandlingPolicyExamples.environment)
            (let __src :=
              CWE.ErrorHandlingPolicyExamples.request
                (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                  CWE.ErrorHandlingPolicyRuntime.Audience.remote);
            CWE.ErrorHandlingPolicyRuntime.Request.mk __src.occurrence __src.input (@none (Option Nat))
              __src.publication)
            (CWE.ErrorHandlingPolicyRuntime.initial (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30))))).responses
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Response
          (CWE.ErrorHandlingPolicyExamples.pageResponse
            (CWE.ErrorHandlingPolicyRuntime.Factory.developer CWE.ErrorHandlingPolicyRuntime.PageKey.ordinary)
            (@List.cons Nat (@OfNat.ofNat Nat 3 (instOfNatNat 3)) (@List.nil Nat))
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
      (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
        (CWE.ErrorHandlingPolicyRuntime.evaluate CWE.ErrorHandlingPolicyExamples.code
            (@some CWE.ErrorHandlingPolicyRuntime.Environment CWE.ErrorHandlingPolicyExamples.environment)
            (let __src :=
              CWE.ErrorHandlingPolicyExamples.request
                (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                  CWE.ErrorHandlingPolicyRuntime.Audience.remote);
            CWE.ErrorHandlingPolicyRuntime.Request.mk __src.occurrence __src.input (@none (Option Nat))
              __src.publication)
            (CWE.ErrorHandlingPolicyRuntime.initial (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30))))).failure
        (@some CWE.ErrorHandlingPolicyRuntime.Failure
          (CWE.ErrorHandlingPolicyRuntime.Failure.observation
            CWE.InformationExposureRuntime.Failure.unknownObservation)))))
) :=
CWE.ErrorHandlingPolicyExamples.unknown_page_and_observer_retain_prior_logs_and_actual_committed_response

theorem error_handling_policy_actual_log_write_requires_no_classification_or_unrelated_configuration : (
And
  (@Eq (List (Prod Nat (List Nat)))
    (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
        CWE.ErrorHandlingPolicyExamples.classificationFreeLogHost
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).logs
    (@List.cons (Prod Nat (List Nat))
      (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons Nat (@OfNat.ofNat Nat 4 (instOfNatNat 4)) (@List.nil Nat)))
      (@List.nil (Prod Nat (List Nat)))))
  (And
    (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
      (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
          CWE.ErrorHandlingPolicyExamples.classificationFreeLogHost
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
      (@List.cons CWE.ErrorHandlingPolicyRuntime.Response CWE.ErrorHandlingPolicyExamples.loggedSuccess
        (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
    (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
      (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.badCode
          CWE.ErrorHandlingPolicyExamples.classificationFreeLogHost
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).failure
      (@none CWE.ErrorHandlingPolicyRuntime.Failure)))
) :=
CWE.ErrorHandlingPolicyExamples.actual_log_write_requires_no_classification_or_unrelated_configuration

theorem error_handling_policy_custom_page_sensitive_classification_is_independent_host_evidence : (
And
  (@Membership.mem (Prod Nat Bool) (List (Prod Nat Bool)) (@List.instMembership (Prod Nat Bool))
    CWE.ErrorHandlingPolicyExamples.sensitivity (@Prod.mk Nat Bool (@OfNat.ofNat Nat 7 (instOfNatNat 7)) true))
  (And
    (@Membership.mem Nat (List Nat) (@List.instMembership Nat)
      (@List.flatMap (Prod Nat (List Nat)) Nat (@Prod.snd Nat (List Nat))
        (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
            CWE.ErrorHandlingPolicyExamples.sensitiveCustom
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
              (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                CWE.ErrorHandlingPolicyRuntime.Audience.remote)
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).outputs)
      (@OfNat.ofNat Nat 7 (instOfNatNat 7)))
    (@Eq (List (Option CWE.ErrorHandlingPolicyRuntime.Factory))
      (@List.map CWE.ErrorHandlingPolicyRuntime.Response (Option CWE.ErrorHandlingPolicyRuntime.Factory)
        (fun response =>
          @Option.map CWE.ErrorHandlingPolicyRuntime.Generated CWE.ErrorHandlingPolicyRuntime.Factory
            CWE.ErrorHandlingPolicyRuntime.Generated.factory response.page)
        (CWE.ErrorHandlingPolicyExamples.workflow CWE.ErrorHandlingPolicyExamples.code
            CWE.ErrorHandlingPolicyExamples.sensitiveCustom
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
              (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                CWE.ErrorHandlingPolicyRuntime.Audience.remote)
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
            (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses)
      (@List.cons (Option CWE.ErrorHandlingPolicyRuntime.Factory)
        (@some CWE.ErrorHandlingPolicyRuntime.Factory
          (CWE.ErrorHandlingPolicyRuntime.Factory.developer CWE.ErrorHandlingPolicyRuntime.PageKey.sensitive))
        (@List.nil (Option CWE.ErrorHandlingPolicyRuntime.Factory)))))
) :=
CWE.ErrorHandlingPolicyExamples.custom_page_sensitive_classification_is_independent_host_evidence

theorem error_handling_policy_unknown_read_evidence_does_not_revoke_actual_return_or_missing_signal : (
∀
  (observer : Option (Option Nat)),
  @Membership.mem (Option (Option Nat)) (List (Option (Option Nat))) (@List.instMembership (Option (Option Nat)))
      (@List.cons (Option (Option Nat)) (@none (Option Nat))
        (@List.cons (Option (Option Nat)) (@some (Option Nat) (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
          (@List.nil (Option (Option Nat)))))
      observer →
    And
      (@CWE.MissingReportOfErrorCondition Nat CWE.ErrorHandlingPolicyRuntime.Execution
        (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response)
        (CWE.ErrorHandlingPolicyRuntime.producerModel (CWE.ErrorHandlingPolicyExamples.observationFailureRun observer))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
      (And
        (@CWE.MissingCustomErrorPage Nat CWE.ErrorHandlingPolicyRuntime.Execution
          (Prod Nat CWE.ErrorHandlingPolicyRuntime.Response) CWE.ErrorHandlingPolicyRuntime.Audience
          (CWE.ErrorHandlingPolicyRuntime.pageModel (CWE.ErrorHandlingPolicyExamples.observationFailureRun observer))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
        (And
          (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
            (CWE.ErrorHandlingPolicyExamples.observationFailureRun observer).result.state.responses
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Response CWE.ErrorHandlingPolicyExamples.default200Response
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
          (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
            (CWE.ErrorHandlingPolicyExamples.observationFailureRun observer).result.state.failure
            (@some CWE.ErrorHandlingPolicyRuntime.Failure
              (CWE.ErrorHandlingPolicyRuntime.Failure.observation
                (@ite CWE.InformationExposureRuntime.Failure (@Eq Bool (@Option.isNone (Option Nat) observer) true)
                  (instDecidableEqBool (@Option.isNone (Option Nat) observer) true)
                  CWE.InformationExposureRuntime.Failure.unknownObservation
                  CWE.InformationExposureRuntime.Failure.unknownAccess))))))
) :=
CWE.ErrorHandlingPolicyExamples.unknown_read_evidence_does_not_revoke_actual_return_or_missing_signal

theorem error_handling_policy_opaque_handler_and_standard_template_never_certify_complete_inventory : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport)
    (CWE.ErrorHandlingPolicyRuntime.inspectCode
      (let __src := CWE.ErrorHandlingPolicyExamples.code;
      CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
        (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
          (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Command CWE.ErrorHandlingPolicyRuntime.Command.unsupported
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Command)))
          (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
            (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 1 (instOfNatNat 1))
              CWE.ErrorHandlingPolicyExamples.httpWarning)
            (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
              (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                CWE.ErrorHandlingPolicyExamples.libraryFailure)
              (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 3 (instOfNatNat 3))
                  CWE.ErrorHandlingPolicyExamples.libraryFailure)
                (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)))))))
      CWE.ErrorHandlingPolicyExamples.environment)
    (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport
      CWE.ErrorHandlingPolicyRuntime.Failure.unsupported))
  (And
    (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport)
      (CWE.ErrorHandlingPolicyRuntime.inspectCode
        (let __src := CWE.ErrorHandlingPolicyExamples.code;
        CWE.ErrorHandlingPolicyRuntime.Code.mk
          (@List.cons
            (Prod (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Protocol)
              CWE.ErrorHandlingPolicyRuntime.Handler)
            (@Prod.mk (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Protocol)
              CWE.ErrorHandlingPolicyRuntime.Handler
              (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Protocol
                CWE.ErrorHandlingPolicyRuntime.Site.calculation CWE.ErrorHandlingPolicyRuntime.Protocol.http)
              (CWE.ErrorHandlingPolicyRuntime.Handler.inline
                (@List.cons CWE.ErrorHandlingPolicyRuntime.Command CWE.ErrorHandlingPolicyRuntime.Command.unsupported
                  (@List.nil CWE.ErrorHandlingPolicyRuntime.Command))))
            (@List.tail
              (Prod (Prod CWE.ErrorHandlingPolicyRuntime.Site CWE.ErrorHandlingPolicyRuntime.Protocol)
                CWE.ErrorHandlingPolicyRuntime.Handler)
              CWE.ErrorHandlingPolicyExamples.code.handlers))
          __src.definitions)
        CWE.ErrorHandlingPolicyExamples.environment)
      (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport
        CWE.ErrorHandlingPolicyRuntime.Failure.unsupported))
    (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport)
      (CWE.ErrorHandlingPolicyRuntime.inspectCode CWE.ErrorHandlingPolicyExamples.code
        (let __src := CWE.ErrorHandlingPolicyExamples.environment;
        CWE.ErrorHandlingPolicyRuntime.Environment.mk __src.files
          (@some (List CWE.ErrorHandlingPolicyRuntime.Strategy)
            (@List.cons CWE.ErrorHandlingPolicyRuntime.Strategy
              (let __src := CWE.ErrorHandlingPolicyExamples.strategy;
              CWE.ErrorHandlingPolicyRuntime.Strategy.mk __src.id
                (@List.cons
                  (Prod (Prod CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol)
                    (List CWE.ErrorHandlingPolicyRuntime.Body))
                  (@Prod.mk (Prod CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol)
                    (List CWE.ErrorHandlingPolicyRuntime.Body)
                    (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol
                      CWE.ErrorHandlingPolicyRuntime.Severity.fatal CWE.ErrorHandlingPolicyRuntime.Protocol.http)
                    (@List.cons CWE.ErrorHandlingPolicyRuntime.Body
                      (@List.cons CWE.ErrorHandlingPolicyRuntime.Command
                        CWE.ErrorHandlingPolicyRuntime.Command.unsupported
                        (@List.nil CWE.ErrorHandlingPolicyRuntime.Command))
                      (@List.nil CWE.ErrorHandlingPolicyRuntime.Body)))
                  (@List.cons
                    (Prod (Prod CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol)
                      (List CWE.ErrorHandlingPolicyRuntime.Body))
                    (@Prod.mk (Prod CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol)
                      (List CWE.ErrorHandlingPolicyRuntime.Body)
                      (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol
                        CWE.ErrorHandlingPolicyRuntime.Severity.recoverable
                        CWE.ErrorHandlingPolicyRuntime.Protocol.http)
                      (@List.cons CWE.ErrorHandlingPolicyRuntime.Body CWE.ErrorHandlingPolicyExamples.httpWarning
                        (@List.nil CWE.ErrorHandlingPolicyRuntime.Body)))
                    (@List.cons
                      (Prod (Prod CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol)
                        (List CWE.ErrorHandlingPolicyRuntime.Body))
                      (@Prod.mk (Prod CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol)
                        (List CWE.ErrorHandlingPolicyRuntime.Body)
                        (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol
                          CWE.ErrorHandlingPolicyRuntime.Severity.fatal CWE.ErrorHandlingPolicyRuntime.Protocol.library)
                        (@List.cons CWE.ErrorHandlingPolicyRuntime.Body CWE.ErrorHandlingPolicyExamples.libraryFailure
                          (@List.nil CWE.ErrorHandlingPolicyRuntime.Body)))
                      (@List.cons
                        (Prod (Prod CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol)
                          (List CWE.ErrorHandlingPolicyRuntime.Body))
                        (@Prod.mk (Prod CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol)
                          (List CWE.ErrorHandlingPolicyRuntime.Body)
                          (@Prod.mk CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol
                            CWE.ErrorHandlingPolicyRuntime.Severity.recoverable
                            CWE.ErrorHandlingPolicyRuntime.Protocol.library)
                          (@List.cons CWE.ErrorHandlingPolicyRuntime.Body CWE.ErrorHandlingPolicyExamples.libraryFailure
                            (@List.nil CWE.ErrorHandlingPolicyRuntime.Body)))
                        (@List.nil
                          (Prod (Prod CWE.ErrorHandlingPolicyRuntime.Severity CWE.ErrorHandlingPolicyRuntime.Protocol)
                            (List CWE.ErrorHandlingPolicyRuntime.Body))))))))
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Strategy)))
          __src.severity __src.configuration __src.pages __src.framework __src.initialStatus __src.statusMeaning
          __src.valueMeaning __src.access))
      (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport
        CWE.ErrorHandlingPolicyRuntime.Failure.unsupported)))
) :=
CWE.ErrorHandlingPolicyExamples.opaque_handler_and_standard_template_never_certify_complete_inventory

theorem error_handling_policy_known_erroneous_bodies_remain_complete_nonstandard_code : (
And
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
    (@Except.map CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport Bool
      CWE.ErrorHandlingPolicyRuntime.standardized
      (CWE.ErrorHandlingPolicyRuntime.inspectCode
        (let __src := CWE.ErrorHandlingPolicyExamples.code;
        CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
          (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
            (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (@List.nil CWE.ErrorHandlingPolicyRuntime.Command))
            (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
              (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                CWE.ErrorHandlingPolicyExamples.httpWarning)
              (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                  CWE.ErrorHandlingPolicyExamples.libraryFailure)
                (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                  (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 3 (instOfNatNat 3))
                    CWE.ErrorHandlingPolicyExamples.libraryFailure)
                  (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)))))))
        CWE.ErrorHandlingPolicyExamples.environment))
    (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure Bool false))
  (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure Bool)
    (@Except.map CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport Bool
      CWE.ErrorHandlingPolicyRuntime.standardized
      (CWE.ErrorHandlingPolicyRuntime.inspectCode
        (let __src := CWE.ErrorHandlingPolicyExamples.code;
        CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
          (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
            (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Command
                (CWE.ErrorHandlingPolicyRuntime.Command.value (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
                (@List.cons CWE.ErrorHandlingPolicyRuntime.Command CWE.ErrorHandlingPolicyRuntime.Command.finish
                  (@List.nil CWE.ErrorHandlingPolicyRuntime.Command))))
            (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
              (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                CWE.ErrorHandlingPolicyExamples.httpWarning)
              (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                  CWE.ErrorHandlingPolicyExamples.libraryFailure)
                (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
                  (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 3 (instOfNatNat 3))
                    CWE.ErrorHandlingPolicyExamples.libraryFailure)
                  (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)))))))
        CWE.ErrorHandlingPolicyExamples.environment))
    (@Except.ok CWE.ErrorHandlingPolicyRuntime.Failure Bool false))
) :=
CWE.ErrorHandlingPolicyExamples.known_erroneous_bodies_remain_complete_nonstandard_code

theorem error_handling_policy_finish_and_first_failure_skip_unexecuted_suffix_without_erasing_static_unknown : (
let
  finished :=
  let __src := CWE.ErrorHandlingPolicyExamples.code;
  CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
    (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
      (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Command CWE.ErrorHandlingPolicyRuntime.Command.finish
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Command CWE.ErrorHandlingPolicyRuntime.Command.unsupported
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Command))))
      (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
        (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          CWE.ErrorHandlingPolicyExamples.httpWarning)
        (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
          (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 2 (instOfNatNat 2))
            CWE.ErrorHandlingPolicyExamples.libraryFailure)
          (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
            (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 3 (instOfNatNat 3))
              CWE.ErrorHandlingPolicyExamples.libraryFailure)
            (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body))))));
let failed :=
  let __src := CWE.ErrorHandlingPolicyExamples.code;
  CWE.ErrorHandlingPolicyRuntime.Code.mk __src.handlers
    (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
      (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Command
          (CWE.ErrorHandlingPolicyRuntime.Command.log
            (CWE.InformationExposureRuntime.Expr.literal (@OfNat.ofNat Nat 4 (instOfNatNat 4))))
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Command CWE.ErrorHandlingPolicyRuntime.Command.unsupported
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Command))))
      (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
        (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          CWE.ErrorHandlingPolicyExamples.httpWarning)
        (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
          (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 2 (instOfNatNat 2))
            CWE.ErrorHandlingPolicyExamples.libraryFailure)
          (@List.cons (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body)
            (@Prod.mk Nat CWE.ErrorHandlingPolicyRuntime.Body (@OfNat.ofNat Nat 3 (instOfNatNat 3))
              CWE.ErrorHandlingPolicyExamples.libraryFailure)
            (@List.nil (Prod Nat CWE.ErrorHandlingPolicyRuntime.Body))))));
And
  (@Eq (List CWE.ErrorHandlingPolicyRuntime.Response)
    (CWE.ErrorHandlingPolicyExamples.workflow finished CWE.ErrorHandlingPolicyExamples.environment
        (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
          (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
            CWE.ErrorHandlingPolicyRuntime.Audience.remote)
          (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
        (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).responses
    (@List.cons CWE.ErrorHandlingPolicyRuntime.Response CWE.ErrorHandlingPolicyExamples.loggedSuccess
      (@List.nil CWE.ErrorHandlingPolicyRuntime.Response)))
  (And
    (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
      (CWE.ErrorHandlingPolicyExamples.workflow finished CWE.ErrorHandlingPolicyExamples.environment
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
            (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
              CWE.ErrorHandlingPolicyRuntime.Audience.remote)
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
          (@some Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)))).failure
      (@none CWE.ErrorHandlingPolicyRuntime.Failure))
    (And
      (@Eq (Except CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport)
        (CWE.ErrorHandlingPolicyRuntime.inspectCode finished CWE.ErrorHandlingPolicyExamples.environment)
        (@Except.error CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.CodeReport
          CWE.ErrorHandlingPolicyRuntime.Failure.unsupported))
      (And
        (@Eq (Option CWE.ErrorHandlingPolicyRuntime.Failure)
          (CWE.ErrorHandlingPolicyExamples.workflow failed CWE.ErrorHandlingPolicyExamples.environment
              (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
                (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                  CWE.ErrorHandlingPolicyRuntime.Audience.remote)
                (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
              (@some Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)))).failure
          (@some CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.writerFull))
        (@Eq (List CWE.ErrorHandlingPolicyRuntime.Failure)
          (@List.filterMap CWE.ErrorHandlingPolicyRuntime.Trace CWE.ErrorHandlingPolicyRuntime.Failure
            (fun event =>
              CWE.ErrorHandlingPolicyExamples.last_page_writer_failure_keeps_only_real_first_failure.match_1
                (fun event => Option CWE.ErrorHandlingPolicyRuntime.Failure) event
                (fun reason => @some CWE.ErrorHandlingPolicyRuntime.Failure reason) fun x =>
                @none CWE.ErrorHandlingPolicyRuntime.Failure)
            (CWE.ErrorHandlingPolicyExamples.workflow failed CWE.ErrorHandlingPolicyExamples.environment
                (@List.cons CWE.ErrorHandlingPolicyRuntime.Input
                  (CWE.ErrorHandlingPolicyExamples.failureInput CWE.ErrorHandlingPolicyRuntime.Protocol.http
                    CWE.ErrorHandlingPolicyRuntime.Audience.remote)
                  (@List.nil CWE.ErrorHandlingPolicyRuntime.Input))
                (@some Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)))).trace)
          (@List.cons CWE.ErrorHandlingPolicyRuntime.Failure CWE.ErrorHandlingPolicyRuntime.Failure.writerFull
            (@List.nil CWE.ErrorHandlingPolicyRuntime.Failure))))))
) :=
CWE.ErrorHandlingPolicyExamples.finish_and_first_failure_skip_unexecuted_suffix_without_erasing_static_unknown

end VulnologyTests.Proofs.ErrorHandlingPolicyExamples
