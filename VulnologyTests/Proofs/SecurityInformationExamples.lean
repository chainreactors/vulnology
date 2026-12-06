import VulnologyExamples.SecurityInformationExamples

namespace VulnologyTests.Proofs.SecurityInformationExamples

theorem security_information_finite_raw_domain_is_complete : (
∀ (input : CWE.SecurityInformationRuntime.Input),
  @Membership.mem CWE.SecurityInformationRuntime.Input (List CWE.SecurityInformationRuntime.Input)
    (@List.instMembership CWE.SecurityInformationRuntime.Input) CWE.SecurityInformationExamples.inputs input
) :=
CWE.SecurityInformationExamples.finite_raw_domain_is_complete

theorem security_information_finite_domain_cardinality : (
And
  (@Eq Nat (@List.length CWE.SecurityInformationRuntime.Input CWE.SecurityInformationExamples.inputs)
    (@OfNat.ofNat Nat 46 (instOfNatNat 46)))
  (@Eq Nat
    (@List.length (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel)
      CWE.SecurityInformationExamples.legal)
    (@OfNat.ofNat Nat 12 (instOfNatNat 12)))
) :=
CWE.SecurityInformationExamples.finite_domain_cardinality

theorem security_information_all_legal_workflows_preserve_security_and_complete : (
∀
  (pair : Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel),
  @Membership.mem (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel)
      (List (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel))
      (@List.instMembership (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel))
      CWE.SecurityInformationExamples.legal pair →
    And
      (CWE.SecurityInformationRuntime.Safe CWE.SecurityInformationExamples.environment
        (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.preserve
          (@Prod.fst CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel pair)
          (@Prod.snd CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel pair)))
      (And
        (@Eq (Option CWE.SecurityInformationRuntime.Failure)
          (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.preserve
              (@Prod.fst CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel pair)
              (@Prod.snd CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel pair)).failure
          (@none CWE.SecurityInformationRuntime.Failure))
        (And
          (@Eq Nat
            (@List.length CWE.SecurityInformationRuntime.Capture
              (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.preserve
                  (@Prod.fst CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel pair)
                  (@Prod.snd CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel pair)).captures)
            (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
          (@Eq Nat
            (@List.length CWE.SecurityInformationRuntime.Use
              (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.preserve
                  (@Prod.fst CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel pair)
                  (@Prod.snd CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Channel pair)).uses)
            (@OfNat.ofNat Nat 2 (instOfNatNat 2)))))
) :=
CWE.SecurityInformationExamples.all_legal_workflows_preserve_security_and_complete

theorem security_information_every_raw_input_has_explicit_behavior : (
@Eq Bool
  (@List.all CWE.SecurityInformationRuntime.Input CWE.SecurityInformationExamples.inputs fun input =>
    let result :=
      CWE.SecurityInformationRuntime.evaluate CWE.SecurityInformationRuntime.Edit.preserve
        (@some CWE.SecurityInformationRuntime.Environment CWE.SecurityInformationExamples.environment)
        (CWE.SecurityInformationExamples.request input)
        (CWE.SecurityInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))));
    CWE.SecurityInformationRuntime.evaluate.match_1 (fun input => Bool) input
      (fun _ =>
        @BEq.beq (Option CWE.SecurityInformationRuntime.Failure)
          (@Option.instBEq CWE.SecurityInformationRuntime.Failure
            (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Failure
              CWE.SecurityInformationRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.unsupported))
      (fun key channel =>
        @ite Bool
          (@Eq Bool
            (@BEq.beq CWE.SecurityInformationRuntime.Key
              (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Key
                CWE.SecurityInformationRuntime.instDecidableEqKey)
              key CWE.SecurityInformationRuntime.Key.unknown)
            true)
          (instDecidableEqBool
            (@BEq.beq CWE.SecurityInformationRuntime.Key
              (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Key
                CWE.SecurityInformationRuntime.instDecidableEqKey)
              key CWE.SecurityInformationRuntime.Key.unknown)
            true)
          (@BEq.beq (Option CWE.SecurityInformationRuntime.Failure)
            (@Option.instBEq CWE.SecurityInformationRuntime.Failure
              (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Failure
                CWE.SecurityInformationRuntime.instDecidableEqFailure))
            result.failure
            (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.unknownSource))
          (@Option.isNone CWE.SecurityInformationRuntime.Failure result.failure))
      (fun key channel =>
        @ite Bool
          (@Eq Bool
            (@BEq.beq CWE.SecurityInformationRuntime.Key
              (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Key
                CWE.SecurityInformationRuntime.instDecidableEqKey)
              key CWE.SecurityInformationRuntime.Key.unknown)
            true)
          (instDecidableEqBool
            (@BEq.beq CWE.SecurityInformationRuntime.Key
              (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Key
                CWE.SecurityInformationRuntime.instDecidableEqKey)
              key CWE.SecurityInformationRuntime.Key.unknown)
            true)
          (@BEq.beq (Option CWE.SecurityInformationRuntime.Failure)
            (@Option.instBEq CWE.SecurityInformationRuntime.Failure
              (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Failure
                CWE.SecurityInformationRuntime.instDecidableEqFailure))
            result.failure
            (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.unknownSource))
          (@BEq.beq (Option CWE.SecurityInformationRuntime.Failure)
            (@Option.instBEq CWE.SecurityInformationRuntime.Failure
              (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Failure
                CWE.SecurityInformationRuntime.instDecidableEqFailure))
            result.failure
            (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.missingRecord)))
      fun key channel =>
      @ite Bool
        (@Eq Bool
          (@BEq.beq CWE.SecurityInformationRuntime.Key
            (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.instDecidableEqKey)
            key CWE.SecurityInformationRuntime.Key.unknown)
          true)
        (instDecidableEqBool
          (@BEq.beq CWE.SecurityInformationRuntime.Key
            (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.instDecidableEqKey)
            key CWE.SecurityInformationRuntime.Key.unknown)
          true)
        (@BEq.beq (Option CWE.SecurityInformationRuntime.Failure)
          (@Option.instBEq CWE.SecurityInformationRuntime.Failure
            (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Failure
              CWE.SecurityInformationRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.unknownSource))
        (@BEq.beq (Option CWE.SecurityInformationRuntime.Failure)
          (@Option.instBEq CWE.SecurityInformationRuntime.Failure
            (@instBEqOfDecidableEq CWE.SecurityInformationRuntime.Failure
              CWE.SecurityInformationRuntime.instDecidableEqFailure))
          result.failure
          (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.missingRecord)))
  true
) :=
CWE.SecurityInformationExamples.every_raw_input_has_explicit_behavior

theorem security_information_improper_recording_drives_actual_incorrect_decision : (
@CWE.InformationLossOrOmission
  Unit (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Use)
  CWE.SecurityInformationRuntime.Use
  (CWE.SecurityInformationRuntime.lossModel CWE.SecurityInformationExamples.environment
    (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.corrupt
      CWE.SecurityInformationRuntime.Key.attack CWE.SecurityInformationRuntime.Channel.record))
  Unit.unit
) :=
CWE.SecurityInformationExamples.improper_recording_drives_actual_incorrect_decision

theorem security_information_missing_record_hampers_actual_later_analysis : (
@CWE.InformationLossOrOmission Unit
  (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Use) CWE.SecurityInformationRuntime.Use
  (CWE.SecurityInformationRuntime.lossModel CWE.SecurityInformationExamples.environment
    (CWE.SecurityInformationExamples.analyzeAfter CWE.SecurityInformationRuntime.Edit.discard
      CWE.SecurityInformationRuntime.Channel.record))
  Unit.unit
) :=
CWE.SecurityInformationExamples.missing_record_hampers_actual_later_analysis

theorem security_information_truncated_record_hampers_actual_later_analysis : (
@CWE.InformationLossOrOmission Unit
  (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Use) CWE.SecurityInformationRuntime.Use
  (CWE.SecurityInformationRuntime.lossModel CWE.SecurityInformationExamples.environment
    (CWE.SecurityInformationExamples.analyzeAfter CWE.SecurityInformationRuntime.Edit.head
      CWE.SecurityInformationRuntime.Channel.record))
  Unit.unit
) :=
CWE.SecurityInformationExamples.truncated_record_hampers_actual_later_analysis

theorem security_information_record_display_and_processing_truncation_are_222 : (
∀
  (channel : CWE.SecurityInformationRuntime.Channel),
  @CWE.TruncationOfSecurityRelevantInformation Unit CWE.SecurityInformationRuntime.Capture
    (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Entry)
    (CWE.SecurityInformationRuntime.truncationModel CWE.SecurityInformationExamples.environment
      (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.head channel
        CWE.SecurityInformationRuntime.Key.attack (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit
) :=
CWE.SecurityInformationExamples.record_display_and_processing_truncation_are_222

theorem security_information_semantic_boundary_cut_is_not_just_a_prefix : (
And
  (@CWE.TruncationOfSecurityRelevantInformation Unit CWE.SecurityInformationRuntime.Capture
    (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Entry)
    (CWE.SecurityInformationRuntime.truncationModel CWE.SecurityInformationExamples.environment
      (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.withoutOrigin
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (And
    (@Eq (List CWE.SecurityInformationRuntime.Cell)
      (CWE.SecurityInformationRuntime.transform CWE.SecurityInformationRuntime.Edit.withoutOrigin
        (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.attack))
      (@List.cons CWE.SecurityInformationRuntime.Cell
        (CWE.SecurityInformationRuntime.Cell.nature CWE.SecurityInformationRuntime.Nature.executable)
        (@List.cons CWE.SecurityInformationRuntime.Cell CWE.SecurityInformationRuntime.Cell.padding
          (@List.nil CWE.SecurityInformationRuntime.Cell))))
    (Not
      (@List.IsPrefix CWE.SecurityInformationRuntime.Cell
        (CWE.SecurityInformationRuntime.transform CWE.SecurityInformationRuntime.Edit.withoutOrigin
          (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.attack))
        (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.attack))))
) :=
CWE.SecurityInformationExamples.semantic_boundary_cut_is_not_just_a_prefix

theorem security_information_obscurity_is_new_after_the_same_projection : (
And
  (@Ne (List CWE.SecurityInformationRuntime.Cell)
    (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.attack)
    (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.benign))
  (And
    (@Eq (List CWE.SecurityInformationRuntime.Cell)
      (CWE.SecurityInformationRuntime.project CWE.SecurityInformationRuntime.Projection.head
        (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.attack))
      (CWE.SecurityInformationRuntime.project CWE.SecurityInformationRuntime.Projection.head
        (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.benign)))
    (And
      (@Ne CWE.SecurityInformationRuntime.Nature CWE.SecurityInformationExamples.attack.nature
        CWE.SecurityInformationExamples.benign.nature)
      (And
        (@Ne (List CWE.SecurityInformationRuntime.Cell)
          (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.attack)
          (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.internal))
        (@Eq (List CWE.SecurityInformationRuntime.Cell)
          (CWE.SecurityInformationRuntime.project CWE.SecurityInformationRuntime.Projection.withoutOrigin
            (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.attack))
          (CWE.SecurityInformationRuntime.project CWE.SecurityInformationRuntime.Projection.withoutOrigin
            (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.internal))))))
) :=
CWE.SecurityInformationExamples.obscurity_is_new_after_the_same_projection

theorem security_information_truncation_without_later_use_does_not_establish_221 : (
And
  (@CWE.TruncationOfSecurityRelevantInformation Unit CWE.SecurityInformationRuntime.Capture
    (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Entry)
    (CWE.SecurityInformationRuntime.truncationModel CWE.SecurityInformationExamples.environment
      (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.head
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
  (Not
    (@CWE.InformationLossOrOmission Unit
      (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Use)
      CWE.SecurityInformationRuntime.Use
      (CWE.SecurityInformationRuntime.lossModel CWE.SecurityInformationExamples.environment
        (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.head
          CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
          (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
      Unit.unit))
) :=
CWE.SecurityInformationExamples.truncation_without_later_use_does_not_establish_221

theorem security_information_improper_record_without_use_does_not_establish_221 : (
Not
  (@CWE.InformationLossOrOmission Unit (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Use)
    CWE.SecurityInformationRuntime.Use
    (CWE.SecurityInformationRuntime.lossModel CWE.SecurityInformationExamples.environment
      (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.corrupt
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
) :=
CWE.SecurityInformationExamples.improper_record_without_use_does_not_establish_221

theorem security_information_missing_record_without_use_does_not_establish_221 : (
Not
  (@CWE.InformationLossOrOmission Unit (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Use)
    CWE.SecurityInformationRuntime.Use
    (CWE.SecurityInformationRuntime.lossModel CWE.SecurityInformationExamples.environment
      (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.discard
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
) :=
CWE.SecurityInformationExamples.missing_record_without_use_does_not_establish_221

theorem security_information_same_input_correct_and_corrupted_decisions_differ : (
And
  (@Eq (Option CWE.SecurityInformationRuntime.Outcome)
    (@Option.map CWE.SecurityInformationRuntime.Use CWE.SecurityInformationRuntime.Outcome
      CWE.SecurityInformationRuntime.Use.outcome
      (@List.head? CWE.SecurityInformationRuntime.Use
        (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.preserve
            CWE.SecurityInformationRuntime.Key.attack CWE.SecurityInformationRuntime.Channel.record).uses))
    (@some CWE.SecurityInformationRuntime.Outcome (CWE.SecurityInformationRuntime.Outcome.decision false)))
  (And
    (@Eq (Option CWE.SecurityInformationRuntime.Use)
      (@List.head? CWE.SecurityInformationRuntime.Use
        (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.corrupt
            CWE.SecurityInformationRuntime.Key.attack CWE.SecurityInformationRuntime.Channel.record).uses)
      (@some CWE.SecurityInformationRuntime.Use CWE.SecurityInformationExamples.badDecision))
    (@Eq (Option CWE.SecurityInformationRuntime.Failure)
      (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.corrupt
          CWE.SecurityInformationRuntime.Key.attack CWE.SecurityInformationRuntime.Channel.record).failure
      (@none CWE.SecurityInformationRuntime.Failure)))
) :=
CWE.SecurityInformationExamples.same_input_correct_and_corrupted_decisions_differ

theorem security_information_full_outputs_preserve_both_properties : (
CWE.SecurityInformationRuntime.Safe
  CWE.SecurityInformationExamples.environment
  (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.preserve
    CWE.SecurityInformationRuntime.Key.attack CWE.SecurityInformationRuntime.Channel.record)
) :=
CWE.SecurityInformationExamples.full_outputs_preserve_both_properties

theorem security_information_unknown_and_ambiguous_inputs_have_no_fallback : (
And
  (@Eq (Option CWE.SecurityInformationRuntime.Failure)
    (CWE.SecurityInformationRuntime.evaluate CWE.SecurityInformationRuntime.Edit.preserve
        (@none CWE.SecurityInformationRuntime.Environment)
        (CWE.SecurityInformationExamples.request
          (CWE.SecurityInformationRuntime.Input.capture CWE.SecurityInformationRuntime.Key.attack
            CWE.SecurityInformationRuntime.Channel.record))
        (CWE.SecurityInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
    (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.unknownEnvironment))
  (And
    (@Eq (Option CWE.SecurityInformationRuntime.Failure)
      (CWE.SecurityInformationRuntime.evaluate CWE.SecurityInformationRuntime.Edit.preserve
          (@some CWE.SecurityInformationRuntime.Environment CWE.SecurityInformationExamples.environment)
          (CWE.SecurityInformationRuntime.Request.mk (@OfNat.ofNat Nat 221 (instOfNatNat 221))
            (@none CWE.SecurityInformationRuntime.Input))
          (CWE.SecurityInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
      (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.unknownInput))
    (And
      (@Eq (Option CWE.SecurityInformationRuntime.Failure)
        (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.preserve
            CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.unknown
            (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))).failure
        (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.unknownSource))
      (And
        (@Eq (Option CWE.SecurityInformationRuntime.Failure)
          (CWE.SecurityInformationRuntime.evaluate CWE.SecurityInformationRuntime.Edit.preserve
              (@some CWE.SecurityInformationRuntime.Environment
                (CWE.SecurityInformationRuntime.Environment.mk
                  (@HAppend.hAppend
                    (List (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum))
                    (List (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum))
                    (List (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum))
                    (@instHAppendOfAppend
                      (List (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum))
                      (@List.instAppend (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum)))
                    CWE.SecurityInformationExamples.environment.sources
                    (@List.cons (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum)
                      (@Prod.mk CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum
                        CWE.SecurityInformationRuntime.Key.attack CWE.SecurityInformationExamples.attack)
                      (@List.nil (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum))))))
              (CWE.SecurityInformationExamples.request
                (CWE.SecurityInformationRuntime.Input.capture CWE.SecurityInformationRuntime.Key.attack
                  CWE.SecurityInformationRuntime.Channel.record))
              (CWE.SecurityInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).failure
          (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.ambiguousSource))
        (@Eq (List CWE.SecurityInformationRuntime.Capture)
          (CWE.SecurityInformationRuntime.evaluate CWE.SecurityInformationRuntime.Edit.preserve
              (@some CWE.SecurityInformationRuntime.Environment
                (CWE.SecurityInformationRuntime.Environment.mk
                  (@HAppend.hAppend
                    (List (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum))
                    (List (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum))
                    (List (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum))
                    (@instHAppendOfAppend
                      (List (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum))
                      (@List.instAppend (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum)))
                    CWE.SecurityInformationExamples.environment.sources
                    (@List.cons (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum)
                      (@Prod.mk CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum
                        CWE.SecurityInformationRuntime.Key.attack CWE.SecurityInformationExamples.attack)
                      (@List.nil (Prod CWE.SecurityInformationRuntime.Key CWE.SecurityInformationRuntime.Datum))))))
              (CWE.SecurityInformationExamples.request
                (CWE.SecurityInformationRuntime.Input.capture CWE.SecurityInformationRuntime.Key.attack
                  CWE.SecurityInformationRuntime.Channel.record))
              (CWE.SecurityInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).captures
          (@List.nil CWE.SecurityInformationRuntime.Capture)))))
) :=
CWE.SecurityInformationExamples.unknown_and_ambiguous_inputs_have_no_fallback

theorem security_information_duplicate_fields_are_explicit_errors : (
And
  (@Eq (Except CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Nature)
    (CWE.SecurityInformationRuntime.readNature
      (@List.cons CWE.SecurityInformationRuntime.Cell
        (CWE.SecurityInformationRuntime.Cell.nature CWE.SecurityInformationRuntime.Nature.executable)
        (@List.cons CWE.SecurityInformationRuntime.Cell
          (CWE.SecurityInformationRuntime.Cell.nature CWE.SecurityInformationRuntime.Nature.executable)
          (@List.nil CWE.SecurityInformationRuntime.Cell))))
    (@Except.error CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Nature
      CWE.SecurityInformationRuntime.Failure.ambiguousNature))
  (And
    (@Eq (Except CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Origin)
      (CWE.SecurityInformationRuntime.readOrigin
        (@List.cons CWE.SecurityInformationRuntime.Cell
          (CWE.SecurityInformationRuntime.Cell.origin CWE.SecurityInformationRuntime.Origin.external)
          (@List.cons CWE.SecurityInformationRuntime.Cell
            (CWE.SecurityInformationRuntime.Cell.origin CWE.SecurityInformationRuntime.Origin.external)
            (@List.nil CWE.SecurityInformationRuntime.Cell))))
      (@Except.error CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Origin
        CWE.SecurityInformationRuntime.Failure.ambiguousOrigin))
    (@Eq (Except CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Outcome)
      (CWE.SecurityInformationRuntime.interpret CWE.SecurityInformationRuntime.UseKind.decision
        (@List.nil CWE.SecurityInformationRuntime.Cell))
      (@Except.error CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Outcome
        CWE.SecurityInformationRuntime.Failure.missingNature)))
) :=
CWE.SecurityInformationExamples.duplicate_fields_are_explicit_errors

theorem security_information_partial_writer_failure_preserves_cells_pending_and_error : (
And
  (@Eq (List (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry))
    (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.preserve
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
        (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)))).outputs
    (@List.cons (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry)
      (@Prod.mk CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationExamples.headEntry)
      (@List.nil (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry))))
  (And
    (@Eq (List CWE.SecurityInformationRuntime.Cell)
      (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.preserve
          CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
          (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)))).pending
      (@List.cons CWE.SecurityInformationRuntime.Cell
        (CWE.SecurityInformationRuntime.Cell.nature CWE.SecurityInformationRuntime.Nature.executable)
        (@List.cons CWE.SecurityInformationRuntime.Cell CWE.SecurityInformationRuntime.Cell.padding
          (@List.nil CWE.SecurityInformationRuntime.Cell))))
    (And
      (@Eq (Option CWE.SecurityInformationRuntime.Failure)
        (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.preserve
            CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
            (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)))).failure
        (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.writerFull))
      (@Eq Nat
        (@List.length CWE.SecurityInformationRuntime.Trace
          (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.preserve
              CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
              (@some Nat (@OfNat.ofNat Nat 1 (instOfNatNat 1)))).trace)
        (@OfNat.ofNat Nat 3 (instOfNatNat 3)))))
) :=
CWE.SecurityInformationExamples.partial_writer_failure_preserves_cells_pending_and_error

theorem security_information_unknown_writer_preserves_admitted_capture : (
And
  (@Eq (List CWE.SecurityInformationRuntime.Capture)
    (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.preserve
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack (@none Nat)).captures
    (@List.cons CWE.SecurityInformationRuntime.Capture
      (CWE.SecurityInformationExamples.actual CWE.SecurityInformationRuntime.Channel.record
        CWE.SecurityInformationRuntime.Key.attack)
      (@List.nil CWE.SecurityInformationRuntime.Capture)))
  (And
    (@Eq (List (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry))
      (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.preserve
          CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack (@none Nat)).outputs
      (@List.cons (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry)
        (@Prod.mk CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry
          CWE.SecurityInformationRuntime.Channel.record
          (CWE.SecurityInformationRuntime.Entry.mk (@OfNat.ofNat Nat 0 (instOfNatNat 0))
            CWE.SecurityInformationRuntime.Key.attack (@List.nil CWE.SecurityInformationRuntime.Cell)))
        (@List.nil (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry))))
    (And
      (@Eq (List CWE.SecurityInformationRuntime.Cell)
        (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.preserve
            CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack (@none Nat)).pending
        (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.attack))
      (@Eq (Option CWE.SecurityInformationRuntime.Failure)
        (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.preserve
            CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack (@none Nat)).failure
        (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.unknownWriter))))
) :=
CWE.SecurityInformationExamples.unknown_writer_preserves_admitted_capture

theorem security_information_first_error_partial_state_and_history_are_stable : (
∀
  (edit : CWE.SecurityInformationRuntime.Edit) (available : Option CWE.SecurityInformationRuntime.Environment)
  (requests : List CWE.SecurityInformationRuntime.Request) (item : CWE.SecurityInformationRuntime.Request)
  (state : CWE.SecurityInformationRuntime.Machine) (reason : CWE.SecurityInformationRuntime.Failure)
  (history : List CWE.SecurityInformationRuntime.Audit),
  @Eq (Option CWE.SecurityInformationRuntime.Failure) state.failure
      (@some CWE.SecurityInformationRuntime.Failure reason) →
    And
      (@Eq CWE.SecurityInformationRuntime.Machine (CWE.SecurityInformationRuntime.evaluate edit available item state)
        state)
      (And
        (@Eq CWE.SecurityInformationRuntime.Machine
          (CWE.SecurityInformationRuntime.run (CWE.SecurityInformationRuntime.evaluate edit) available requests state)
          state)
        (@Eq (Prod CWE.SecurityInformationRuntime.Machine (List CWE.SecurityInformationRuntime.Audit))
          (CWE.SecurityInformationRuntime.execute (CWE.SecurityInformationRuntime.evaluate edit) available item state
            history)
          (@Prod.mk CWE.SecurityInformationRuntime.Machine (List CWE.SecurityInformationRuntime.Audit) state history)))
) :=
CWE.SecurityInformationExamples.first_error_partial_state_and_history_are_stable

theorem security_information_every_fresh_execution_appends_exact_audit : (
∀
  (operation : CWE.SecurityInformationRuntime.Operation) (available : Option CWE.SecurityInformationRuntime.Environment)
  (item : CWE.SecurityInformationRuntime.Request) (state : CWE.SecurityInformationRuntime.Machine)
  (history : List CWE.SecurityInformationRuntime.Audit),
  @Eq (Option CWE.SecurityInformationRuntime.Failure) state.failure (@none CWE.SecurityInformationRuntime.Failure) →
    @Eq (Prod CWE.SecurityInformationRuntime.Machine (List CWE.SecurityInformationRuntime.Audit))
      (CWE.SecurityInformationRuntime.execute operation available item state history)
      (@Prod.mk CWE.SecurityInformationRuntime.Machine (List CWE.SecurityInformationRuntime.Audit)
        (operation available item state)
        (@HAppend.hAppend (List CWE.SecurityInformationRuntime.Audit) (List CWE.SecurityInformationRuntime.Audit)
          (List CWE.SecurityInformationRuntime.Audit)
          (@instHAppendOfAppend (List CWE.SecurityInformationRuntime.Audit)
            (@List.instAppend CWE.SecurityInformationRuntime.Audit))
          history
          (@List.cons CWE.SecurityInformationRuntime.Audit
            (@CWE.AuditedEvaluation.Audit.mk CWE.SecurityInformationRuntime.Summary item.occurrence
              (CWE.SecurityInformationRuntime.summary (operation available item state)))
            (@List.nil CWE.SecurityInformationRuntime.Audit))))
) :=
CWE.SecurityInformationExamples.every_fresh_execution_appends_exact_audit

theorem security_information_deny_all_does_not_prove_legitimate_availability : (
And
  (CWE.SecurityInformationRuntime.Safe CWE.SecurityInformationExamples.environment
    (CWE.SecurityInformationExamples.deny
      (@some CWE.SecurityInformationRuntime.Environment CWE.SecurityInformationExamples.environment)
      (CWE.SecurityInformationExamples.request
        (CWE.SecurityInformationRuntime.Input.capture CWE.SecurityInformationRuntime.Key.attack
          CWE.SecurityInformationRuntime.Channel.record))
      (CWE.SecurityInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))))
  (@Eq (List CWE.SecurityInformationRuntime.Capture)
    (CWE.SecurityInformationExamples.deny
        (@some CWE.SecurityInformationRuntime.Environment CWE.SecurityInformationExamples.environment)
        (CWE.SecurityInformationExamples.request
          (CWE.SecurityInformationRuntime.Input.capture CWE.SecurityInformationRuntime.Key.attack
            CWE.SecurityInformationRuntime.Channel.record))
        (CWE.SecurityInformationRuntime.initial (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8))))).captures
    (@List.nil CWE.SecurityInformationRuntime.Capture))
) :=
CWE.SecurityInformationExamples.deny_all_does_not_prove_legitimate_availability

theorem security_information_forged_report_does_not_create_actual_cells : (
let reported :=
  let __src :=
    CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.discard
      CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
      (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)));
  CWE.SecurityInformationRuntime.Machine.mk __src.captures __src.outputs __src.uses __src.remainingCells __src.pending
    __src.failure __src.trace (@OfNat.ofNat Nat 3 (instOfNatNat 3));
And
  (@Eq (List (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry)) reported.outputs
    (@List.nil (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry)))
  (@Eq Nat reported.reportedCells (@OfNat.ofNat Nat 3 (instOfNatNat 3)))
) :=
CWE.SecurityInformationExamples.forged_report_does_not_create_actual_cells

theorem security_information_harmless_padding_cut_preserves_decision_and_analysis : (
And
  (Not
    (@CWE.InformationLossOrOmission Unit
      (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Use)
      CWE.SecurityInformationRuntime.Use
      (CWE.SecurityInformationRuntime.lossModel CWE.SecurityInformationExamples.environment
        (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.withoutPadding
          CWE.SecurityInformationRuntime.Key.attack CWE.SecurityInformationRuntime.Channel.record))
      Unit.unit))
  (Not
    (@CWE.TruncationOfSecurityRelevantInformation Unit CWE.SecurityInformationRuntime.Capture
      (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Entry)
      (CWE.SecurityInformationRuntime.truncationModel CWE.SecurityInformationExamples.environment
        (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.withoutPadding
          CWE.SecurityInformationRuntime.Key.attack CWE.SecurityInformationRuntime.Channel.record))
      Unit.unit))
) :=
CWE.SecurityInformationExamples.harmless_padding_cut_preserves_decision_and_analysis

theorem security_information_ordinary_information_truncation_has_no_security_relevance : (
Not
  (@CWE.TruncationOfSecurityRelevantInformation Unit CWE.SecurityInformationRuntime.Capture
    (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Entry)
    (CWE.SecurityInformationRuntime.truncationModel CWE.SecurityInformationExamples.environment
      (CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.head
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.ordinary
        (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)))))
    Unit.unit)
) :=
CWE.SecurityInformationExamples.ordinary_information_truncation_has_no_security_relevance

theorem security_information_existing_equal_meanings_are_not_new_obscurity : (
And
  (@Eq (List CWE.SecurityInformationRuntime.Cell)
    (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.benign)
    (CWE.SecurityInformationRuntime.payload CWE.SecurityInformationExamples.ordinary))
  (Not
    (Or
      (@Ne CWE.SecurityInformationRuntime.Origin CWE.SecurityInformationExamples.benign.origin
        CWE.SecurityInformationExamples.ordinary.origin)
      (@Ne CWE.SecurityInformationRuntime.Nature CWE.SecurityInformationExamples.benign.nature
        CWE.SecurityInformationExamples.ordinary.nature)))
) :=
CWE.SecurityInformationExamples.existing_equal_meanings_are_not_new_obscurity

theorem security_information_valid_but_wrong_recording_is_not_truncation : (
Not
  (@CWE.TruncationOfSecurityRelevantInformation Unit CWE.SecurityInformationRuntime.Capture
    (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Entry)
    (CWE.SecurityInformationRuntime.truncationModel CWE.SecurityInformationExamples.environment
      (CWE.SecurityInformationExamples.workflow CWE.SecurityInformationRuntime.Edit.corrupt
        CWE.SecurityInformationRuntime.Key.attack CWE.SecurityInformationRuntime.Channel.record))
    Unit.unit)
) :=
CWE.SecurityInformationExamples.valid_but_wrong_recording_is_not_truncation

theorem security_information_duplicate_key_failure_is_not_caused_by_one_truncated_record : (
And
  (@Eq (Option CWE.SecurityInformationRuntime.Failure) CWE.SecurityInformationExamples.duplicateState.failure
    (@some CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Failure.ambiguousRecord))
  (Not
    (@CWE.InformationLossOrOmission Unit
      (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Use)
      CWE.SecurityInformationRuntime.Use
      (CWE.SecurityInformationRuntime.lossModel CWE.SecurityInformationExamples.environment
        CWE.SecurityInformationExamples.duplicateState)
      Unit.unit))
) :=
CWE.SecurityInformationExamples.duplicate_key_failure_is_not_caused_by_one_truncated_record

theorem security_information_repair_only_the_consumed_occurrence_restores_reference : (
And
  (@Eq (Except CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Outcome)
    (CWE.SecurityInformationRuntime.readFrom CWE.SecurityInformationRuntime.Key.attack
      CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.UseKind.decision
      CWE.SecurityInformationExamples.badDecision.observed)
    (@Except.ok CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Outcome
      (CWE.SecurityInformationRuntime.Outcome.decision true)))
  (And
    (@Eq (Except CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Outcome)
      (CWE.SecurityInformationRuntime.readFrom CWE.SecurityInformationRuntime.Key.attack
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.UseKind.decision
        (CWE.SecurityInformationRuntime.repair
          (CWE.SecurityInformationExamples.actual CWE.SecurityInformationRuntime.Channel.record
            CWE.SecurityInformationRuntime.Key.attack)
          CWE.SecurityInformationExamples.attack CWE.SecurityInformationExamples.badDecision.observed))
      (@Except.ok CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Outcome
        (CWE.SecurityInformationRuntime.Outcome.decision false)))
    (@Eq (Except CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Outcome)
      (CWE.SecurityInformationRuntime.readFrom CWE.SecurityInformationRuntime.Key.attack
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.UseKind.analysis
        (CWE.SecurityInformationRuntime.repair
          (CWE.SecurityInformationExamples.actual CWE.SecurityInformationRuntime.Channel.record
            CWE.SecurityInformationRuntime.Key.attack)
          CWE.SecurityInformationExamples.attack
          (@List.nil (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry))))
      (@Except.ok CWE.SecurityInformationRuntime.Failure CWE.SecurityInformationRuntime.Outcome
        (CWE.SecurityInformationRuntime.Outcome.analysis CWE.SecurityInformationRuntime.Origin.external
          CWE.SecurityInformationRuntime.Nature.executable))))
) :=
CWE.SecurityInformationExamples.repair_only_the_consumed_occurrence_restores_reference

theorem security_information_forged_consumer_outcome_cannot_establish_recording_causality : (
let forged :=
  CWE.SecurityInformationRuntime.Use.mk CWE.SecurityInformationRuntime.Key.attack
    CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.UseKind.decision
    (CWE.SecurityInformationRuntime.Outcome.decision true)
    (@List.cons (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry)
      (@Prod.mk CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry
        CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationExamples.fullEntry)
      (@List.nil (Prod CWE.SecurityInformationRuntime.Channel CWE.SecurityInformationRuntime.Entry)))
    (@List.cons CWE.SecurityInformationRuntime.Capture
      (CWE.SecurityInformationExamples.actual CWE.SecurityInformationRuntime.Channel.record
        CWE.SecurityInformationRuntime.Key.attack)
      (@List.nil CWE.SecurityInformationRuntime.Capture));
let state :=
  let __src :=
    CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.preserve
      CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
      (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)));
  CWE.SecurityInformationRuntime.Machine.mk __src.captures __src.outputs
    (@List.cons CWE.SecurityInformationRuntime.Use forged (@List.nil CWE.SecurityInformationRuntime.Use))
    __src.remainingCells __src.pending __src.failure __src.trace __src.reportedCells;
Not
  (@CWE.InformationLossOrOmission Unit (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Use)
    CWE.SecurityInformationRuntime.Use
    (CWE.SecurityInformationRuntime.lossModel CWE.SecurityInformationExamples.environment state) Unit.unit)
) :=
CWE.SecurityInformationExamples.forged_consumer_outcome_cannot_establish_recording_causality

theorem security_information_later_capture_cannot_explain_an_earlier_consumer_outcome : (
let early :=
  let __src := CWE.SecurityInformationExamples.badDecision;
  CWE.SecurityInformationRuntime.Use.mk __src.key __src.channel __src.kind __src.outcome __src.observed
    (@List.nil CWE.SecurityInformationRuntime.Capture);
let state :=
  let __src :=
    CWE.SecurityInformationExamples.captureOnly CWE.SecurityInformationRuntime.Edit.corrupt
      CWE.SecurityInformationRuntime.Channel.record CWE.SecurityInformationRuntime.Key.attack
      (@some Nat (@OfNat.ofNat Nat 8 (instOfNatNat 8)));
  CWE.SecurityInformationRuntime.Machine.mk __src.captures __src.outputs
    (@List.cons CWE.SecurityInformationRuntime.Use early (@List.nil CWE.SecurityInformationRuntime.Use))
    __src.remainingCells __src.pending __src.failure __src.trace __src.reportedCells;
Not
  (@CWE.InformationLossOrOmission Unit (Prod CWE.SecurityInformationRuntime.Capture CWE.SecurityInformationRuntime.Use)
    CWE.SecurityInformationRuntime.Use
    (CWE.SecurityInformationRuntime.lossModel CWE.SecurityInformationExamples.environment state) Unit.unit)
) :=
CWE.SecurityInformationExamples.later_capture_cannot_explain_an_earlier_consumer_outcome

end VulnologyTests.Proofs.SecurityInformationExamples
