import VulnologyExamples.ErrorMessageProvenanceExamples

namespace VulnologyTests.Proofs.ErrorMessageProvenanceExamples

theorem error_message_provenance_full_raw_input_domain_is_complete : (
∀
  (input : CWE.ErrorMessageProvenanceRuntime.Input),
  @Membership.mem CWE.ErrorMessageProvenanceRuntime.Input (List CWE.ErrorMessageProvenanceRuntime.Input)
    (@List.instMembership CWE.ErrorMessageProvenanceRuntime.Input) CWE.ErrorMessageProvenanceExamples.inputs input
) :=
CWE.ErrorMessageProvenanceExamples.full_raw_input_domain_is_complete

theorem error_message_provenance_finite_domain_cardinality : (
And
  (@Eq Nat (@List.length CWE.ErrorMessageProvenanceRuntime.Input CWE.ErrorMessageProvenanceExamples.inputs)
    (@OfNat.ofNat Nat 22 (instOfNatNat 22)))
  (@Eq Nat (@List.length CWE.ErrorMessageProvenanceRuntime.Input CWE.ErrorMessageProvenanceExamples.legal)
    (@OfNat.ofNat Nat 11 (instOfNatNat 11)))
) :=
CWE.ErrorMessageProvenanceExamples.finite_domain_cardinality

theorem error_message_provenance_all_legal_operations_complete_without_sensitive_errors : (
∀
  (input : CWE.ErrorMessageProvenanceRuntime.Input),
  @Membership.mem CWE.ErrorMessageProvenanceRuntime.Input (List CWE.ErrorMessageProvenanceRuntime.Input)
      (@List.instMembership CWE.ErrorMessageProvenanceRuntime.Input) CWE.ErrorMessageProvenanceExamples.legal input →
    And
      (CWE.ErrorMessageProvenanceRuntime.Safe CWE.ErrorMessageProvenanceExamples.environment
        (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceRuntime.safe
          (CWE.ErrorMessageProvenanceExamples.request input) (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
      (And
        (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
          (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceRuntime.safe
              (CWE.ErrorMessageProvenanceExamples.request input)
              (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).failure
          (@none CWE.ErrorMessageProvenanceRuntime.Failure))
        (@Eq Nat
          (@List.length CWE.ErrorMessageProvenanceRuntime.Event
            (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceRuntime.safe
                (CWE.ErrorMessageProvenanceExamples.request input)
                (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).events)
          (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
) :=
CWE.ErrorMessageProvenanceExamples.all_legal_operations_complete_without_sensitive_errors

theorem error_message_provenance_every_raw_input_has_explicit_behavior : (
@Eq Bool
  (@List.all CWE.ErrorMessageProvenanceRuntime.Input CWE.ErrorMessageProvenanceExamples.inputs fun input =>
    let result :=
      CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceRuntime.safe
        (CWE.ErrorMessageProvenanceExamples.request input) (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)));
    CWE.ErrorMessageProvenanceExamples.every_raw_input_has_explicit_behavior.match_1 (fun input => Bool) input
      (fun _ =>
        @BEq.beq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
          (@Option.instBEq CWE.ErrorMessageProvenanceRuntime.Failure
            (@instBEqOfDecidableEq CWE.ErrorMessageProvenanceRuntime.Failure
              CWE.ErrorMessageProvenanceRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.unknownFile))
      (fun numerator denominator =>
        @BEq.beq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
          (@Option.instBEq CWE.ErrorMessageProvenanceRuntime.Failure
            (@instBEqOfDecidableEq CWE.ErrorMessageProvenanceRuntime.Failure
              CWE.ErrorMessageProvenanceRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.unknownOrigin))
      (fun _ =>
        @BEq.beq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
          (@Option.instBEq CWE.ErrorMessageProvenanceRuntime.Failure
            (@instBEqOfDecidableEq CWE.ErrorMessageProvenanceRuntime.Failure
              CWE.ErrorMessageProvenanceRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.unsupported))
      (fun _ => @Option.isNone CWE.ErrorMessageProvenanceRuntime.Failure result.failure)
      (fun _ => @Option.isNone CWE.ErrorMessageProvenanceRuntime.Failure result.failure) fun numerator denominator =>
      @Option.isNone CWE.ErrorMessageProvenanceRuntime.Failure result.failure)
  true
) :=
CWE.ErrorMessageProvenanceExamples.every_raw_input_has_explicit_behavior

theorem error_message_provenance_actual_missing_file_check_creates_210 : (
@CWE.SelfGeneratedSensitiveError Unit
  CWE.ErrorMessageProvenanceRuntime.Message Nat CWE.ErrorMessageProvenanceRuntime.Event Nat
  (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment
    (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
      CWE.ErrorMessageProvenanceExamples.fileRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
  Unit.unit
) :=
CWE.ErrorMessageProvenanceExamples.actual_missing_file_check_creates_210

theorem error_message_provenance_real_external_divide_failure_creates_211 : (
@CWE.ExternallyGeneratedSensitiveError
  Unit CWE.ErrorMessageProvenanceRuntime.Message Nat CWE.ErrorMessageProvenanceRuntime.Event Nat
  (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment
    (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
      CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
  Unit.unit
) :=
CWE.ErrorMessageProvenanceExamples.real_external_divide_failure_creates_211

theorem error_message_provenance_self_generation_is_sensitive_without_any_read : (
And
  (@CWE.SelfGeneratedSensitiveError Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
    CWE.ErrorMessageProvenanceRuntime.Event Nat
    (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
        CWE.ErrorMessageProvenanceExamples.fileRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (And
    (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
          CWE.ErrorMessageProvenanceExamples.fileRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).readings
      (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
        (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          CWE.InformationExposureRuntime.Reading.notRequested)
        (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
    (Not
      (@CWE.ExposureOfSensitiveInformation Unit CWE.ErrorMessageProvenanceRuntime.Message Nat Nat
        (CWE.ErrorMessageProvenanceRuntime.exposureModel CWE.ErrorMessageProvenanceExamples.environment
          (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
            CWE.ErrorMessageProvenanceExamples.fileRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
        Unit.unit)))
) :=
CWE.ErrorMessageProvenanceExamples.self_generation_is_sensitive_without_any_read

theorem error_message_provenance_external_generation_is_sensitive_without_any_read : (
And
  (@CWE.ExternallyGeneratedSensitiveError Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
    CWE.ErrorMessageProvenanceRuntime.Event Nat
    (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
        CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (And
    (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
          CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).readings
      (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
        (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          CWE.InformationExposureRuntime.Reading.notRequested)
        (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
    (Not
      (@CWE.ExposureOfSensitiveInformation Unit CWE.ErrorMessageProvenanceRuntime.Message Nat Nat
        (CWE.ErrorMessageProvenanceRuntime.exposureModel CWE.ErrorMessageProvenanceExamples.environment
          (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
            CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
        Unit.unit)))
) :=
CWE.ErrorMessageProvenanceExamples.external_generation_is_sensitive_without_any_read

theorem error_message_provenance_external_raw_and_local_wrapper_have_separate_provenance : (
And
  (@CWE.SelfGeneratedSensitiveError Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
    CWE.ErrorMessageProvenanceRuntime.Event Nat
    (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.wrapped
        CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (And
    (@CWE.ExternallyGeneratedSensitiveError Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
      CWE.ErrorMessageProvenanceRuntime.Event Nat
      (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment
        (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.wrapped
          CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
      Unit.unit)
    (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.wrapped
          CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).productions
      (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)
        (@Prod.mk CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message
          (CWE.ErrorMessageProvenanceRuntime.Factory.external (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
          CWE.ErrorMessageProvenanceExamples.externalMessage)
        (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)
          (@Prod.mk CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message
            (CWE.ErrorMessageProvenanceRuntime.Factory.wrapper (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
            CWE.ErrorMessageProvenanceExamples.wrapperMessage)
          (@List.nil (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))))))
) :=
CWE.ErrorMessageProvenanceExamples.external_raw_and_local_wrapper_have_separate_provenance

theorem error_message_provenance_catch_before_external_renderer_does_not_create_external_error : (
And
  (@Eq (List CWE.ErrorMessageProvenanceRuntime.Event)
    (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceRuntime.safe
        CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).events
    (@List.cons CWE.ErrorMessageProvenanceRuntime.Event CWE.ErrorMessageProvenanceExamples.callEvent
      (@List.nil CWE.ErrorMessageProvenanceRuntime.Event)))
  (And
    (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceRuntime.safe
          CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).productions
      (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)
        (@Prod.mk CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message
          (CWE.ErrorMessageProvenanceRuntime.Factory.caught (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
          (CWE.ErrorMessageProvenanceRuntime.Message.mk (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (CWE.InformationExposureRuntime.Artifact.error CWE.InformationExposureRuntime.Origin.product
              (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)) (@List.nil Nat)))))
        (@List.nil (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))))
    (CWE.ErrorMessageProvenanceRuntime.Safe CWE.ErrorMessageProvenanceExamples.environment
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceRuntime.safe
        CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))))
) :=
CWE.ErrorMessageProvenanceExamples.catch_before_external_renderer_does_not_create_external_error

theorem error_message_provenance_scrubbing_wrapper_preserves_original_external_message : (
And
  (@CWE.ExternallyGeneratedSensitiveError Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
    CWE.ErrorMessageProvenanceRuntime.Event Nat
    (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.cleanWrapper
        CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
    (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.cleanWrapper
        CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).productions
    (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)
      (@Prod.mk CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message
        (CWE.ErrorMessageProvenanceRuntime.Factory.external (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
        CWE.ErrorMessageProvenanceExamples.externalMessage)
      (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)
        (@Prod.mk CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message
          (CWE.ErrorMessageProvenanceRuntime.Factory.wrapper (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
          (CWE.ErrorMessageProvenanceRuntime.Message.mk (@OfNat.ofNat Nat 1 (instOfNatNat 1))
            (CWE.InformationExposureRuntime.Artifact.error CWE.InformationExposureRuntime.Origin.product
              (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20))
                (@List.cons Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)) (@List.nil Nat))))))
        (@List.nil (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)))))
) :=
CWE.ErrorMessageProvenanceExamples.scrubbing_wrapper_preserves_original_external_message

theorem error_message_provenance_host_external_formatter_can_scrub_its_own_actual_payload : (
let approved :=
  let __src := CWE.ErrorMessageProvenanceExamples.environment;
  CWE.ErrorMessageProvenanceRuntime.Environment.mk __src.files
    (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.EngineKey CWE.ErrorMessageProvenanceRuntime.Engine)
      (@Prod.mk CWE.ErrorMessageProvenanceRuntime.EngineKey CWE.ErrorMessageProvenanceRuntime.Engine
        CWE.ErrorMessageProvenanceRuntime.EngineKey.runtime
        (let __src := CWE.ErrorMessageProvenanceExamples.engine;
        CWE.ErrorMessageProvenanceRuntime.Engine.mk __src.location __src.diagnostic true))
      (@List.nil (Prod CWE.ErrorMessageProvenanceRuntime.EngineKey CWE.ErrorMessageProvenanceRuntime.Engine)))
    __src.sensitivity __src.authorization __src.access;
let result :=
  CWE.ErrorMessageProvenanceRuntime.evaluate CWE.ErrorMessageProvenanceExamples.propagated
    (@some CWE.ErrorMessageProvenanceRuntime.Environment approved) CWE.ErrorMessageProvenanceExamples.callRequest
    (CWE.ErrorMessageProvenanceRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
And
  (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
    result.productions
    (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)
      (@Prod.mk CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message
        (CWE.ErrorMessageProvenanceRuntime.Factory.external (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
        (CWE.ErrorMessageProvenanceRuntime.Message.mk (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (CWE.InformationExposureRuntime.Artifact.error CWE.InformationExposureRuntime.Origin.environment
            (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)) (@List.nil Nat)))))
      (@List.nil (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))))
  (CWE.ErrorMessageProvenanceRuntime.Safe approved result)
) :=
CWE.ErrorMessageProvenanceExamples.host_external_formatter_can_scrub_its_own_actual_payload

theorem error_message_provenance_successful_real_operations_do_not_generate_diagnostics : (
And
  (@Eq (List CWE.ErrorMessageProvenanceRuntime.Event)
    (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
        (CWE.ErrorMessageProvenanceExamples.request
          (CWE.ErrorMessageProvenanceRuntime.Input.open CWE.ErrorMessageProvenanceRuntime.FileKey.present))
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).events
    (@List.cons CWE.ErrorMessageProvenanceRuntime.Event
      (CWE.ErrorMessageProvenanceRuntime.Event.file (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        CWE.ErrorMessageProvenanceRuntime.FileKey.present CWE.ErrorMessageProvenanceExamples.existing
        (CWE.ErrorMessageProvenanceRuntime.Result.value (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
      (@List.nil CWE.ErrorMessageProvenanceRuntime.Event)))
  (And
    (@Eq (List CWE.ErrorMessageProvenanceRuntime.Event)
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
          (CWE.ErrorMessageProvenanceExamples.request
            (CWE.ErrorMessageProvenanceRuntime.Input.divide CWE.ErrorMessageProvenanceRuntime.EngineKey.runtime
              CWE.ErrorMessageProvenanceRuntime.Argument.two CWE.ErrorMessageProvenanceRuntime.Argument.one))
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).events
      (@List.cons CWE.ErrorMessageProvenanceRuntime.Event
        (CWE.ErrorMessageProvenanceRuntime.Event.call (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          CWE.ErrorMessageProvenanceRuntime.EngineKey.runtime CWE.ErrorMessageProvenanceExamples.engine
          (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (CWE.ErrorMessageProvenanceRuntime.Result.value (@OfNat.ofNat Nat 2 (instOfNatNat 2))))
        (@List.nil CWE.ErrorMessageProvenanceRuntime.Event)))
    (And
      (@Eq (List CWE.ErrorMessageProvenanceRuntime.Event)
        (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
            (CWE.ErrorMessageProvenanceExamples.request
              (CWE.ErrorMessageProvenanceRuntime.Input.divide CWE.ErrorMessageProvenanceRuntime.EngineKey.runtime
                CWE.ErrorMessageProvenanceRuntime.Argument.one CWE.ErrorMessageProvenanceRuntime.Argument.two))
            (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).events
        (@List.cons CWE.ErrorMessageProvenanceRuntime.Event
          (CWE.ErrorMessageProvenanceRuntime.Event.call (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            CWE.ErrorMessageProvenanceRuntime.EngineKey.runtime CWE.ErrorMessageProvenanceExamples.engine
            (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@OfNat.ofNat Nat 2 (instOfNatNat 2))
            (CWE.ErrorMessageProvenanceRuntime.Result.value (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
          (@List.nil CWE.ErrorMessageProvenanceRuntime.Event)))
      (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
        (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
            (CWE.ErrorMessageProvenanceExamples.request
              (CWE.ErrorMessageProvenanceRuntime.Input.divide CWE.ErrorMessageProvenanceRuntime.EngineKey.runtime
                CWE.ErrorMessageProvenanceRuntime.Argument.two CWE.ErrorMessageProvenanceRuntime.Argument.one))
            (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).productions
        (@List.nil (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)))))
) :=
CWE.ErrorMessageProvenanceExamples.successful_real_operations_do_not_generate_diagnostics

theorem error_message_provenance_unknown_or_ambiguous_producer_is_not_defaulted : (
And
  (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
    (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
        (CWE.ErrorMessageProvenanceExamples.request
          (CWE.ErrorMessageProvenanceRuntime.Input.divide CWE.ErrorMessageProvenanceRuntime.EngineKey.unknown
            CWE.ErrorMessageProvenanceRuntime.Argument.one CWE.ErrorMessageProvenanceRuntime.Argument.zero))
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).failure
    (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.unknownOrigin))
  (And
    (@Eq (List CWE.ErrorMessageProvenanceRuntime.Event)
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
          (CWE.ErrorMessageProvenanceExamples.request
            (CWE.ErrorMessageProvenanceRuntime.Input.divide CWE.ErrorMessageProvenanceRuntime.EngineKey.unknown
              CWE.ErrorMessageProvenanceRuntime.Argument.one CWE.ErrorMessageProvenanceRuntime.Argument.zero))
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).events
      (@List.nil CWE.ErrorMessageProvenanceRuntime.Event))
    (And
      (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
        (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
            (CWE.ErrorMessageProvenanceExamples.request
              (CWE.ErrorMessageProvenanceRuntime.Input.divide CWE.ErrorMessageProvenanceRuntime.EngineKey.unknown
                CWE.ErrorMessageProvenanceRuntime.Argument.one CWE.ErrorMessageProvenanceRuntime.Argument.zero))
            (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).productions
        (@List.nil (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)))
      (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
        (CWE.ErrorMessageProvenanceRuntime.evaluate CWE.ErrorMessageProvenanceExamples.propagated
            (@some CWE.ErrorMessageProvenanceRuntime.Environment
              (let __src := CWE.ErrorMessageProvenanceExamples.environment;
              CWE.ErrorMessageProvenanceRuntime.Environment.mk __src.files
                (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.EngineKey CWE.ErrorMessageProvenanceRuntime.Engine)
                  (@Prod.mk CWE.ErrorMessageProvenanceRuntime.EngineKey CWE.ErrorMessageProvenanceRuntime.Engine
                    CWE.ErrorMessageProvenanceRuntime.EngineKey.runtime CWE.ErrorMessageProvenanceExamples.engine)
                  (@List.cons
                    (Prod CWE.ErrorMessageProvenanceRuntime.EngineKey CWE.ErrorMessageProvenanceRuntime.Engine)
                    (@Prod.mk CWE.ErrorMessageProvenanceRuntime.EngineKey CWE.ErrorMessageProvenanceRuntime.Engine
                      CWE.ErrorMessageProvenanceRuntime.EngineKey.runtime CWE.ErrorMessageProvenanceExamples.engine)
                    (@List.nil
                      (Prod CWE.ErrorMessageProvenanceRuntime.EngineKey CWE.ErrorMessageProvenanceRuntime.Engine))))
                __src.sensitivity __src.authorization __src.access))
            CWE.ErrorMessageProvenanceExamples.callRequest
            (CWE.ErrorMessageProvenanceRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
        (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.ambiguousOrigin))))
) :=
CWE.ErrorMessageProvenanceExamples.unknown_or_ambiguous_producer_is_not_defaulted

theorem error_message_provenance_content_admission_error_preserves_actual_error_condition : (
let result :=
  CWE.ErrorMessageProvenanceRuntime.evaluate CWE.ErrorMessageProvenanceExamples.verbose
    (@some CWE.ErrorMessageProvenanceRuntime.Environment
      (let __src := CWE.ErrorMessageProvenanceExamples.environment;
      CWE.ErrorMessageProvenanceRuntime.Environment.mk __src.files __src.engines (@none (List (Prod Nat Bool)))
        __src.authorization __src.access))
    CWE.ErrorMessageProvenanceExamples.fileRequest
    (CWE.ErrorMessageProvenanceRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
And
  (@Eq (List CWE.ErrorMessageProvenanceRuntime.Event) result.events
    (@List.cons CWE.ErrorMessageProvenanceRuntime.Event CWE.ErrorMessageProvenanceExamples.fileEvent
      (@List.nil CWE.ErrorMessageProvenanceRuntime.Event)))
  (And (@Eq (List Nat) result.conditions (@List.cons Nat (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@List.nil Nat)))
    (And
      (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
        result.productions
        (@List.nil (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)))
      (And
        (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure) result.failure
          (@some CWE.ErrorMessageProvenanceRuntime.Failure
            (CWE.ErrorMessageProvenanceRuntime.Failure.content
              CWE.InformationExposureRuntime.Failure.unknownSensitivity)))
        (@Eq Nat (@List.length CWE.ErrorMessageProvenanceRuntime.Trace result.trace)
          (@OfNat.ofNat Nat 3 (instOfNatNat 3))))))
) :=
CWE.ErrorMessageProvenanceExamples.content_admission_error_preserves_actual_error_condition

theorem error_message_provenance_actual_output_read_exposes_same_sensitive_information : (
@CWE.ExposureOfSensitiveInformation
  Unit CWE.ErrorMessageProvenanceRuntime.Message Nat Nat
  (CWE.ErrorMessageProvenanceRuntime.exposureModel CWE.ErrorMessageProvenanceExamples.environment
    (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
      (CWE.ErrorMessageProvenanceExamples.publicRequest
        (CWE.ErrorMessageProvenanceRuntime.Input.open CWE.ErrorMessageProvenanceRuntime.FileKey.missing))
      (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
  Unit.unit
) :=
CWE.ErrorMessageProvenanceExamples.actual_output_read_exposes_same_sensitive_information

theorem error_message_provenance_hiding_after_generation_does_not_erase_210 : (
let hidden :=
  let __src :=
    CWE.ErrorMessageProvenanceExamples.publicRequest
      (CWE.ErrorMessageProvenanceRuntime.Input.open CWE.ErrorMessageProvenanceRuntime.FileKey.missing);
  CWE.ErrorMessageProvenanceRuntime.Request.mk __src.occurrence __src.input __src.observer (@none Nat);
And
  (@CWE.SelfGeneratedSensitiveError Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
    CWE.ErrorMessageProvenanceRuntime.Event Nat
    (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose hidden
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (And
    (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading))
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose hidden
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).readings
      (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
        (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          CWE.InformationExposureRuntime.Reading.notPublished)
        (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
    (Not
      (@CWE.ExposureOfSensitiveInformation Unit CWE.ErrorMessageProvenanceRuntime.Message Nat Nat
        (CWE.ErrorMessageProvenanceRuntime.exposureModel CWE.ErrorMessageProvenanceExamples.environment
          (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose hidden
            (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
        Unit.unit)))
) :=
CWE.ErrorMessageProvenanceExamples.hiding_after_generation_does_not_erase_210

theorem error_message_provenance_partial_delivery_keeps_generated_secret_and_actual_public_prefix : (
let result :=
  CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
    (CWE.ErrorMessageProvenanceExamples.publicRequest
      (CWE.ErrorMessageProvenanceRuntime.Input.open CWE.ErrorMessageProvenanceRuntime.FileKey.missing))
    (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)));
And
  (@CWE.SelfGeneratedSensitiveError Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
    CWE.ErrorMessageProvenanceRuntime.Event Nat
    (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment result) Unit.unit)
  (And
    (@Eq (List (Prod Nat (List Nat))) result.outputs
      (@List.cons (Prod Nat (List Nat))
        (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10)) (@List.nil Nat)))
        (@List.nil (Prod Nat (List Nat)))))
    (And (@Eq (List Nat) result.pending (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700)) (@List.nil Nat)))
      (And
        (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure) result.failure
          (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.writerFull))
        (And
          (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading)) result.readings
            (@List.cons (Prod Nat CWE.InformationExposureRuntime.Reading)
              (@Prod.mk Nat CWE.InformationExposureRuntime.Reading (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                (CWE.InformationExposureRuntime.Reading.obtained (@OfNat.ofNat Nat 99 (instOfNatNat 99))
                  (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                  (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10)) (@List.nil Nat))))
              (@List.nil (Prod Nat CWE.InformationExposureRuntime.Reading))))
          (Not
            (@CWE.ExposureOfSensitiveInformation Unit CWE.ErrorMessageProvenanceRuntime.Message Nat Nat
              (CWE.ErrorMessageProvenanceRuntime.exposureModel CWE.ErrorMessageProvenanceExamples.environment result)
              Unit.unit))))))
) :=
CWE.ErrorMessageProvenanceExamples.partial_delivery_keeps_generated_secret_and_actual_public_prefix

theorem error_message_provenance_unknown_writer_keeps_generated_artifact_and_unwritten_cells : (
And
  (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
    (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
        CWE.ErrorMessageProvenanceExamples.fileRequest (@none Nat)).productions
    (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)
      (@Prod.mk CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message
        (CWE.ErrorMessageProvenanceRuntime.Factory.checked (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
        CWE.ErrorMessageProvenanceExamples.productMessage)
      (@List.nil (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))))
  (And
    (@Eq (List (Prod Nat (List Nat)))
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
          CWE.ErrorMessageProvenanceExamples.fileRequest (@none Nat)).outputs
      (@List.cons (Prod Nat (List Nat)) (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@List.nil Nat))
        (@List.nil (Prod Nat (List Nat)))))
    (And
      (@Eq (List Nat)
        (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
            CWE.ErrorMessageProvenanceExamples.fileRequest (@none Nat)).pending
        (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10))
          (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700)) (@List.nil Nat))))
      (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
        (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
            CWE.ErrorMessageProvenanceExamples.fileRequest (@none Nat)).failure
        (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.unknownWriter))))
) :=
CWE.ErrorMessageProvenanceExamples.unknown_writer_keeps_generated_artifact_and_unwritten_cells

theorem error_message_provenance_claimed_origin_does_not_change_actual_factory_provenance : (
let claimed :=
  let __src :=
    CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
      CWE.ErrorMessageProvenanceExamples.fileRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)));
  CWE.ErrorMessageProvenanceRuntime.Machine.mk __src.events __src.conditions __src.productions __src.outputs
    __src.readings __src.remainingCells __src.pending __src.failure __src.trace
    (@List.cons (Prod Nat (Option CWE.InformationExposureRuntime.Origin))
      (@Prod.mk Nat (Option CWE.InformationExposureRuntime.Origin) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
        (@some CWE.InformationExposureRuntime.Origin CWE.InformationExposureRuntime.Origin.environment))
      (@List.nil (Prod Nat (Option CWE.InformationExposureRuntime.Origin))));
@CWE.SelfGeneratedSensitiveError Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
  CWE.ErrorMessageProvenanceRuntime.Event Nat
  (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment claimed) Unit.unit
) :=
CWE.ErrorMessageProvenanceExamples.claimed_origin_does_not_change_actual_factory_provenance

theorem error_message_provenance_formatter_uses_actual_value_sensitivity : (
And
  (@Eq (Except CWE.InformationExposureRuntime.Failure CWE.InformationExposureRuntime.Content)
    (CWE.InformationExposureRuntime.construct (@List.nil (Prod Nat Nat))
      ((CWE.InformationExposureRuntime.Expr.literal (@OfNat.ofNat Nat 800 (instOfNatNat 800))).append
        (CWE.InformationExposureRuntime.Expr.literal (@OfNat.ofNat Nat 30 (instOfNatNat 30)))))
    (@Except.ok CWE.InformationExposureRuntime.Failure CWE.InformationExposureRuntime.Content
      (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800))
        (@List.cons Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)) (@List.nil Nat)))))
  (@Eq CWE.InformationExposureRuntime.Content
    (CWE.InformationExposureRuntime.filterContent true
      (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 800 (instOfNatNat 800)) true)
        (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 30 (instOfNatNat 30)) false)
          (@List.nil (Prod Nat Bool)))))
    (@List.cons Nat (@OfNat.ofNat Nat 30 (instOfNatNat 30)) (@List.nil Nat)))
) :=
CWE.ErrorMessageProvenanceExamples.formatter_uses_actual_value_sensitivity

theorem error_message_provenance_every_fresh_execution_appends_exact_audit : (
∀
  (operation : CWE.ErrorMessageProvenanceRuntime.Operation)
  (available : Option CWE.ErrorMessageProvenanceRuntime.Environment) (item : CWE.ErrorMessageProvenanceRuntime.Request)
  (state : CWE.ErrorMessageProvenanceRuntime.Machine) (history : List CWE.ErrorMessageProvenanceRuntime.Audit),
  @Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure) state.failure
      (@none CWE.ErrorMessageProvenanceRuntime.Failure) →
    @Eq (Prod CWE.ErrorMessageProvenanceRuntime.Machine (List CWE.ErrorMessageProvenanceRuntime.Audit))
      (CWE.ErrorMessageProvenanceRuntime.execute operation available item state history)
      (@Prod.mk CWE.ErrorMessageProvenanceRuntime.Machine (List CWE.ErrorMessageProvenanceRuntime.Audit)
        (operation available item state)
        (@HAppend.hAppend (List CWE.ErrorMessageProvenanceRuntime.Audit) (List CWE.ErrorMessageProvenanceRuntime.Audit)
          (List CWE.ErrorMessageProvenanceRuntime.Audit)
          (@instHAppendOfAppend (List CWE.ErrorMessageProvenanceRuntime.Audit)
            (@List.instAppend CWE.ErrorMessageProvenanceRuntime.Audit))
          history
          (@List.cons CWE.ErrorMessageProvenanceRuntime.Audit
            (@CWE.AuditedEvaluation.Audit.mk CWE.ErrorMessageProvenanceRuntime.Summary item.occurrence
              (CWE.ErrorMessageProvenanceRuntime.summary (operation available item state)))
            (@List.nil CWE.ErrorMessageProvenanceRuntime.Audit))))
) :=
CWE.ErrorMessageProvenanceExamples.every_fresh_execution_appends_exact_audit

theorem error_message_provenance_first_failure_partial_state_and_history_are_stable : (
∀
  (program : CWE.ErrorMessageProvenanceRuntime.Program)
  (available : Option CWE.ErrorMessageProvenanceRuntime.Environment)
  (requests : List CWE.ErrorMessageProvenanceRuntime.Request) (item : CWE.ErrorMessageProvenanceRuntime.Request)
  (state : CWE.ErrorMessageProvenanceRuntime.Machine) (reason : CWE.ErrorMessageProvenanceRuntime.Failure)
  (history : List CWE.ErrorMessageProvenanceRuntime.Audit),
  @Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure) state.failure
      (@some CWE.ErrorMessageProvenanceRuntime.Failure reason) →
    And
      (@Eq CWE.ErrorMessageProvenanceRuntime.Machine
        (CWE.ErrorMessageProvenanceRuntime.evaluate program available item state) state)
      (And
        (@Eq CWE.ErrorMessageProvenanceRuntime.Machine
          (CWE.ErrorMessageProvenanceRuntime.run (CWE.ErrorMessageProvenanceRuntime.evaluate program) available requests
            state)
          state)
        (@Eq (Prod CWE.ErrorMessageProvenanceRuntime.Machine (List CWE.ErrorMessageProvenanceRuntime.Audit))
          (CWE.ErrorMessageProvenanceRuntime.execute (CWE.ErrorMessageProvenanceRuntime.evaluate program) available item
            state history)
          (@Prod.mk CWE.ErrorMessageProvenanceRuntime.Machine (List CWE.ErrorMessageProvenanceRuntime.Audit) state
            history)))
) :=
CWE.ErrorMessageProvenanceExamples.first_failure_partial_state_and_history_are_stable

theorem error_message_provenance_deny_all_cannot_prove_legitimate_availability : (
And
  (CWE.ErrorMessageProvenanceRuntime.Safe CWE.ErrorMessageProvenanceExamples.environment
    (CWE.ErrorMessageProvenanceExamples.deny
      (@some CWE.ErrorMessageProvenanceRuntime.Environment CWE.ErrorMessageProvenanceExamples.environment)
      CWE.ErrorMessageProvenanceExamples.fileRequest
      (CWE.ErrorMessageProvenanceRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))))
  (And
    (@Eq (List CWE.ErrorMessageProvenanceRuntime.Event)
      (CWE.ErrorMessageProvenanceExamples.deny
          (@some CWE.ErrorMessageProvenanceRuntime.Environment CWE.ErrorMessageProvenanceExamples.environment)
          CWE.ErrorMessageProvenanceExamples.fileRequest
          (CWE.ErrorMessageProvenanceRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).events
      (@List.nil CWE.ErrorMessageProvenanceRuntime.Event))
    (@Eq (List CWE.ErrorMessageProvenanceRuntime.Event)
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceRuntime.safe
          CWE.ErrorMessageProvenanceExamples.fileRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).events
      (@List.cons CWE.ErrorMessageProvenanceRuntime.Event CWE.ErrorMessageProvenanceExamples.fileEvent
        (@List.nil CWE.ErrorMessageProvenanceRuntime.Event))))
) :=
CWE.ErrorMessageProvenanceExamples.deny_all_cannot_prove_legitimate_availability

theorem error_message_provenance_external_renderer_ignores_product_formatter_options : (
@Eq
  CWE.ErrorMessageProvenanceRuntime.Machine
  (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
    CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))
  (CWE.ErrorMessageProvenanceExamples.output
    (let __src := CWE.ErrorMessageProvenanceExamples.propagated;
    CWE.ErrorMessageProvenanceRuntime.Program.mk false false __src.handler false)
    CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))
) :=
CWE.ErrorMessageProvenanceExamples.external_renderer_ignores_product_formatter_options

theorem error_message_provenance_explicit_unknown_and_equal_duplicate_evidence_are_errors : (
And
  (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
    (CWE.ErrorMessageProvenanceRuntime.evaluate CWE.ErrorMessageProvenanceRuntime.safe
        (@none CWE.ErrorMessageProvenanceRuntime.Environment) CWE.ErrorMessageProvenanceExamples.fileRequest
        (CWE.ErrorMessageProvenanceRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
    (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.unknownEnvironment))
  (And
    (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceRuntime.safe
          (let __src := CWE.ErrorMessageProvenanceExamples.fileRequest;
          CWE.ErrorMessageProvenanceRuntime.Request.mk __src.occurrence (@none CWE.ErrorMessageProvenanceRuntime.Input)
            __src.observer __src.publication)
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).failure
      (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.unknownInput))
    (And
      (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
        (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceRuntime.safe
            (let __src := CWE.ErrorMessageProvenanceExamples.fileRequest;
            CWE.ErrorMessageProvenanceRuntime.Request.mk __src.occurrence __src.input (@none (Option Nat))
              __src.publication)
            (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).failure
        (@some CWE.ErrorMessageProvenanceRuntime.Failure
          (CWE.ErrorMessageProvenanceRuntime.Failure.content
            CWE.InformationExposureRuntime.Failure.unknownObservation)))
      (And
        (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
          (CWE.ErrorMessageProvenanceRuntime.evaluate CWE.ErrorMessageProvenanceRuntime.safe
              (@some CWE.ErrorMessageProvenanceRuntime.Environment
                (let __src := CWE.ErrorMessageProvenanceExamples.environment;
                CWE.ErrorMessageProvenanceRuntime.Environment.mk
                  (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.FileKey CWE.ErrorMessageProvenanceRuntime.File)
                    (@Prod.mk CWE.ErrorMessageProvenanceRuntime.FileKey CWE.ErrorMessageProvenanceRuntime.File
                      CWE.ErrorMessageProvenanceRuntime.FileKey.missing CWE.ErrorMessageProvenanceExamples.absent)
                    (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.FileKey CWE.ErrorMessageProvenanceRuntime.File)
                      (@Prod.mk CWE.ErrorMessageProvenanceRuntime.FileKey CWE.ErrorMessageProvenanceRuntime.File
                        CWE.ErrorMessageProvenanceRuntime.FileKey.missing CWE.ErrorMessageProvenanceExamples.absent)
                      (@List.nil
                        (Prod CWE.ErrorMessageProvenanceRuntime.FileKey CWE.ErrorMessageProvenanceRuntime.File))))
                  __src.engines __src.sensitivity __src.authorization __src.access))
              CWE.ErrorMessageProvenanceExamples.fileRequest
              (CWE.ErrorMessageProvenanceRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
          (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.ambiguousFile))
        (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure)
          (CWE.ErrorMessageProvenanceRuntime.evaluate CWE.ErrorMessageProvenanceRuntime.safe
              (@some CWE.ErrorMessageProvenanceRuntime.Environment
                (let __src := CWE.ErrorMessageProvenanceExamples.environment;
                CWE.ErrorMessageProvenanceRuntime.Environment.mk __src.files __src.engines
                  (@some (List (Prod Nat Bool))
                    (@HAppend.hAppend (List (Prod Nat Bool)) (List (Prod Nat Bool)) (List (Prod Nat Bool))
                      (@instHAppendOfAppend (List (Prod Nat Bool)) (@List.instAppend (Prod Nat Bool)))
                      CWE.ErrorMessageProvenanceExamples.policy
                      (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 700 (instOfNatNat 700)) true)
                        (@List.nil (Prod Nat Bool)))))
                  __src.authorization __src.access))
              CWE.ErrorMessageProvenanceExamples.fileRequest
              (CWE.ErrorMessageProvenanceRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
          (@some CWE.ErrorMessageProvenanceRuntime.Failure
            (CWE.ErrorMessageProvenanceRuntime.Failure.content
              CWE.InformationExposureRuntime.Failure.ambiguousSensitivity))))))
) :=
CWE.ErrorMessageProvenanceExamples.explicit_unknown_and_equal_duplicate_evidence_are_errors

theorem error_message_provenance_later_origin_error_retains_prior_message_output_and_trace : (
let prior :=
  CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
    CWE.ErrorMessageProvenanceExamples.fileRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)));
let result :=
  CWE.ErrorMessageProvenanceRuntime.evaluate CWE.ErrorMessageProvenanceExamples.propagated
    (@some CWE.ErrorMessageProvenanceRuntime.Environment CWE.ErrorMessageProvenanceExamples.environment)
    (CWE.ErrorMessageProvenanceExamples.request
      (CWE.ErrorMessageProvenanceRuntime.Input.divide CWE.ErrorMessageProvenanceRuntime.EngineKey.unknown
        CWE.ErrorMessageProvenanceRuntime.Argument.one CWE.ErrorMessageProvenanceRuntime.Argument.zero))
    prior;
And (@Eq (List CWE.ErrorMessageProvenanceRuntime.Event) result.events prior.events)
  (And
    (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
      result.productions prior.productions)
    (And (@Eq (List (Prod Nat (List Nat))) result.outputs prior.outputs)
      (And (@Eq (List (Prod Nat CWE.InformationExposureRuntime.Reading)) result.readings prior.readings)
        (And
          (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure) result.failure
            (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.unknownOrigin))
          (@Eq (List CWE.ErrorMessageProvenanceRuntime.Trace) result.trace
            (@HAppend.hAppend (List CWE.ErrorMessageProvenanceRuntime.Trace)
              (List CWE.ErrorMessageProvenanceRuntime.Trace) (List CWE.ErrorMessageProvenanceRuntime.Trace)
              (@instHAppendOfAppend (List CWE.ErrorMessageProvenanceRuntime.Trace)
                (@List.instAppend CWE.ErrorMessageProvenanceRuntime.Trace))
              prior.trace
              (@List.cons CWE.ErrorMessageProvenanceRuntime.Trace
                (CWE.ErrorMessageProvenanceRuntime.Trace.error CWE.ErrorMessageProvenanceRuntime.Failure.unknownOrigin)
                (@List.nil CWE.ErrorMessageProvenanceRuntime.Trace))))))))
) :=
CWE.ErrorMessageProvenanceExamples.later_origin_error_retains_prior_message_output_and_trace

theorem error_message_provenance_secondary_error_is_logged_without_replacing_first_failure : (
let prior :=
  CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
    (CWE.ErrorMessageProvenanceExamples.publicRequest
      (CWE.ErrorMessageProvenanceRuntime.Input.open CWE.ErrorMessageProvenanceRuntime.FileKey.missing))
    (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)));
let result :=
  CWE.ErrorMessageProvenanceRuntime.fail prior
    (CWE.ErrorMessageProvenanceRuntime.Failure.observation CWE.InformationExposureRuntime.Failure.unknownAccess);
And
  (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure) result.failure
    (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.writerFull))
  (And
    (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
      result.productions prior.productions)
    (And
      (@Eq (List (Prod Nat (List Nat))) result.outputs
        (@List.cons (Prod Nat (List Nat))
          (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            (@List.cons Nat (@OfNat.ofNat Nat 10 (instOfNatNat 10)) (@List.nil Nat)))
          (@List.nil (Prod Nat (List Nat)))))
      (And (@Eq (List Nat) result.pending (@List.cons Nat (@OfNat.ofNat Nat 700 (instOfNatNat 700)) (@List.nil Nat)))
        (@Eq (List CWE.ErrorMessageProvenanceRuntime.Trace) result.trace
          (@HAppend.hAppend (List CWE.ErrorMessageProvenanceRuntime.Trace)
            (List CWE.ErrorMessageProvenanceRuntime.Trace) (List CWE.ErrorMessageProvenanceRuntime.Trace)
            (@instHAppendOfAppend (List CWE.ErrorMessageProvenanceRuntime.Trace)
              (@List.instAppend CWE.ErrorMessageProvenanceRuntime.Trace))
            prior.trace
            (@List.cons CWE.ErrorMessageProvenanceRuntime.Trace
              (CWE.ErrorMessageProvenanceRuntime.Trace.error
                (CWE.ErrorMessageProvenanceRuntime.Failure.observation
                  CWE.InformationExposureRuntime.Failure.unknownAccess))
              (@List.nil CWE.ErrorMessageProvenanceRuntime.Trace)))))))
) :=
CWE.ErrorMessageProvenanceExamples.secondary_error_is_logged_without_replacing_first_failure

theorem error_message_provenance_both_actual_provenance_branches_refine_sensitive_error_parent : (
And
  (@CWE.SensitiveErrorMessage Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
    (CWE.ErrorMessageProvenanceRuntime.insertionModel CWE.ErrorMessageProvenanceExamples.environment
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.verbose
        CWE.ErrorMessageProvenanceExamples.fileRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (@CWE.SensitiveErrorMessage Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
    (CWE.ErrorMessageProvenanceRuntime.insertionModel CWE.ErrorMessageProvenanceExamples.environment
      (CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
        CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
) :=
CWE.ErrorMessageProvenanceExamples.both_actual_provenance_branches_refine_sensitive_error_parent

theorem error_message_provenance_host_policy_is_independent_of_source_cached_sensitivity : (
let rewritten :=
  let __src := CWE.ErrorMessageProvenanceExamples.environment;
  CWE.ErrorMessageProvenanceRuntime.Environment.mk __src.files __src.engines
    (@some (List (Prod Nat Bool))
      (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 10 (instOfNatNat 10)) false)
        (@List.cons (Prod Nat Bool) (@Prod.mk Nat Bool (@OfNat.ofNat Nat 700 (instOfNatNat 700)) false)
          (@List.nil (Prod Nat Bool)))))
    __src.authorization __src.access;
let result :=
  CWE.ErrorMessageProvenanceRuntime.evaluate CWE.ErrorMessageProvenanceExamples.verbose
    (@some CWE.ErrorMessageProvenanceRuntime.Environment rewritten) CWE.ErrorMessageProvenanceExamples.fileRequest
    (CWE.ErrorMessageProvenanceRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
And
  (@Eq (List (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))
    result.productions
    (@List.cons (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message)
      (@Prod.mk CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message
        (CWE.ErrorMessageProvenanceRuntime.Factory.checked (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
        CWE.ErrorMessageProvenanceExamples.productMessage)
      (@List.nil (Prod CWE.ErrorMessageProvenanceRuntime.Factory CWE.ErrorMessageProvenanceRuntime.Message))))
  (@CWE.SelfGeneratedSensitiveError Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
    CWE.ErrorMessageProvenanceRuntime.Event Nat
    (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment result) Unit.unit)
) :=
CWE.ErrorMessageProvenanceExamples.host_policy_is_independent_of_source_cached_sensitivity

theorem error_message_provenance_partial_external_delivery_keeps_actual_external_generation : (
let result :=
  CWE.ErrorMessageProvenanceExamples.output CWE.ErrorMessageProvenanceExamples.propagated
    CWE.ErrorMessageProvenanceExamples.callRequest (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)));
And
  (@CWE.ExternallyGeneratedSensitiveError Unit CWE.ErrorMessageProvenanceRuntime.Message Nat
    CWE.ErrorMessageProvenanceRuntime.Event Nat
    (CWE.ErrorMessageProvenanceRuntime.provenanceModel CWE.ErrorMessageProvenanceExamples.environment result) Unit.unit)
  (And
    (@Eq (List (Prod Nat (List Nat))) result.outputs
      (@List.cons (Prod Nat (List Nat))
        (@Prod.mk Nat (List Nat) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
          (@List.cons Nat (@OfNat.ofNat Nat 20 (instOfNatNat 20)) (@List.nil Nat)))
        (@List.nil (Prod Nat (List Nat)))))
    (And (@Eq (List Nat) result.pending (@List.cons Nat (@OfNat.ofNat Nat 800 (instOfNatNat 800)) (@List.nil Nat)))
      (@Eq (Option CWE.ErrorMessageProvenanceRuntime.Failure) result.failure
        (@some CWE.ErrorMessageProvenanceRuntime.Failure CWE.ErrorMessageProvenanceRuntime.Failure.writerFull))))
) :=
CWE.ErrorMessageProvenanceExamples.partial_external_delivery_keeps_actual_external_generation

end VulnologyTests.Proofs.ErrorMessageProvenanceExamples
