import VulnologyExamples.IncompleteCleanupExamples

namespace VulnologyTests.Proofs.IncompleteCleanupExamples

theorem incomplete_cleanup_actual_use_and_host_end_with_omitted_erasure_is_459 : (
@CWE.IncompleteCleanup
  CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.omittedLiteral
  CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 10 (instOfNatNat 10))
) :=
CWE.IncompleteCleanupExamples.actual_use_and_host_end_with_omitted_erasure_is_459

theorem incomplete_cleanup_omission_in_actual_two_stage_process_retains_original_sensitive_cell : (
@CWE.IncompleteMultistepCleanup
  Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer Nat
  CWE.IncompleteCleanupRuntime.Information CWE.IncompleteCleanupExamples.omittedNote
  (@OfNat.ofNat Nat 10 (instOfNatNat 10))
) :=
CWE.IncompleteCleanupExamples.omission_in_actual_two_stage_process_retains_original_sensitive_cell

theorem incomplete_cleanup_safe_implementation_genuinely_reads_overwrites_and_releases : (
And
  (@Eq (Option (Prod (List Int) Bool))
    (@Option.map CWE.TypedResourceProtocol.Resource (Prod (List Int) Bool)
      (fun resource => @Prod.mk (List Int) Bool resource.words resource.live)
      (CWE.TypedResourceProtocol.lookupAddress
        (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.safeCode
                    CWE.IncompleteCleanupExamples.environment
                    (CWE.IncompleteCleanupExamples.inputs
                      (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                        (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
                    (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.resource.heap.resources
        (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
    (@some (Prod (List Int) Bool)
      (@Prod.mk (List Int) Bool
        (@List.cons Int (@OfNat.ofNat Int 0 (@instOfNat 0))
          (@List.cons Int (@OfNat.ofNat Int 0 (@instOfNat 0)) (@List.nil Int)))
        false)))
  (And
    (@Eq (Option CWE.IncompleteCleanupRuntime.Failure)
      (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.safeCode
              CWE.IncompleteCleanupExamples.environment
              (CWE.IncompleteCleanupExamples.inputs
                (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                  (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
              (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.failure
      (@none CWE.IncompleteCleanupRuntime.Failure))
    (@Eq (Option Bool)
      (@CWE.SupportingResourceCleanup.completedAsRequired CWE.IncompleteCleanupRuntime.Pointer Nat
        CWE.IncompleteCleanupExamples.safeLiteral CWE.IncompleteCleanupExamples.pointer
        (@OfNat.ofNat Nat 12 (instOfNatNat 12)))
      (@some Bool true)))
) :=
CWE.IncompleteCleanupExamples.safe_implementation_genuinely_reads_overwrites_and_releases

theorem incomplete_cleanup_completed_actual_cleanup_excludes_literal_defect : (
Not
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.safeLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 12 (instOfNatNat 12)))
) :=
CWE.IncompleteCleanupExamples.completed_actual_cleanup_excludes_literal_defect

theorem incomplete_cleanup_partial_overwrite_keeps_prior_cells_and_stops_before_release : (
And
  (@Eq (Option (Prod (List Int) Bool))
    (@Option.map CWE.TypedResourceProtocol.Resource (Prod (List Int) Bool)
      (fun resource => @Prod.mk (List Int) Bool resource.words resource.live)
      (CWE.TypedResourceProtocol.lookupAddress
        (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.oversizedAfterPrefix
                    CWE.IncompleteCleanupExamples.environment
                    (CWE.IncompleteCleanupExamples.inputs
                      (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                        (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
                    (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.resource.heap.resources
        (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
    (@some (Prod (List Int) Bool)
      (@Prod.mk (List Int) Bool
        (@List.cons Int (@OfNat.ofNat Int 0 (@instOfNat 0))
          (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int)))
        true)))
  (And
    (@Eq (Option CWE.IncompleteCleanupRuntime.Failure)
      (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.oversizedAfterPrefix
              CWE.IncompleteCleanupExamples.environment
              (CWE.IncompleteCleanupExamples.inputs
                (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                  (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
              (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.failure
      (@some CWE.IncompleteCleanupRuntime.Failure
        (CWE.IncompleteCleanupRuntime.Failure.primitive CWE.ResourceClearingRuntime.Failure.oversizedClear)))
    (@Eq (List CWE.IncompleteCleanupRuntime.Step)
      (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.oversizedAfterPrefix
              CWE.IncompleteCleanupExamples.environment
              (CWE.IncompleteCleanupExamples.inputs
                (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                  (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
              (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.pending
      (@List.cons CWE.IncompleteCleanupRuntime.Step
        (CWE.IncompleteCleanupRuntime.Step.erase
          (CWE.IncompleteCleanupOperations.Erasure.prefix (@OfNat.ofNat Nat 3 (instOfNatNat 3))))
        (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.release
          (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.finish
            (@List.nil CWE.IncompleteCleanupRuntime.Step))))))
) :=
CWE.IncompleteCleanupExamples.partial_overwrite_keeps_prior_cells_and_stops_before_release

theorem incomplete_cleanup_release_before_clear_preserves_actual_residue_and_first_error : (
And
  (@Eq (Option (Prod (List Int) Bool))
    (@Option.map CWE.TypedResourceProtocol.Resource (Prod (List Int) Bool)
      (fun resource => @Prod.mk (List Int) Bool resource.words resource.live)
      (CWE.TypedResourceProtocol.lookupAddress
        (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.reversed
                    CWE.IncompleteCleanupExamples.environment
                    (CWE.IncompleteCleanupExamples.inputs
                      (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                        (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
                    (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.resource.heap.resources
        (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
    (@some (Prod (List Int) Bool)
      (@Prod.mk (List Int) Bool
        (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
          (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int)))
        false)))
  (And
    (@Eq (Option CWE.IncompleteCleanupRuntime.Failure)
      (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.reversed
              CWE.IncompleteCleanupExamples.environment
              (CWE.IncompleteCleanupExamples.inputs
                (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                  (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
              (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.failure
      (@some CWE.IncompleteCleanupRuntime.Failure
        (CWE.IncompleteCleanupRuntime.Failure.primitive
          (CWE.ResourceClearingRuntime.Failure.heap CWE.TypedResourceProtocol.Failure.released))))
    (@Eq (List CWE.IncompleteCleanupRuntime.Step)
      (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.reversed
              CWE.IncompleteCleanupExamples.environment
              (CWE.IncompleteCleanupExamples.inputs
                (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                  (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
              (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.pending
      (@List.cons CWE.IncompleteCleanupRuntime.Step
        (CWE.IncompleteCleanupRuntime.Step.erase CWE.IncompleteCleanupOperations.Erasure.full)
        (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.finish
          (@List.nil CWE.IncompleteCleanupRuntime.Step)))))
) :=
CWE.IncompleteCleanupExamples.release_before_clear_preserves_actual_residue_and_first_error

theorem incomplete_cleanup_unknown_body_is_retained_in_runtime_and_inspection_diagnostics : (
And
  (@Eq (Option CWE.IncompleteCleanupRuntime.Failure)
    (CWE.IncompleteCleanupExamples.workflow
            (CWE.IncompleteCleanupRuntime.Code.mk (@none (List CWE.IncompleteCleanupRuntime.Step)))
            CWE.IncompleteCleanupExamples.environment
            (CWE.IncompleteCleanupExamples.inputs
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.failure
    (@some CWE.IncompleteCleanupRuntime.Failure CWE.IncompleteCleanupRuntime.Failure.unknownBody))
  (And
    (@Eq
      (Except CWE.IncompleteCleanupRuntime.Failure
        (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
      (@Prod.fst
        (Except CWE.IncompleteCleanupRuntime.Failure
          (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
        (List CWE.IncompleteCleanupRuntime.Diagnostic)
        (CWE.IncompleteCleanupRuntime.observeLiteral
          (CWE.IncompleteCleanupExamples.workflow
            (CWE.IncompleteCleanupRuntime.Code.mk (@none (List CWE.IncompleteCleanupRuntime.Step)))
            CWE.IncompleteCleanupExamples.environment
            (CWE.IncompleteCleanupExamples.inputs
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.nil CWE.IncompleteCleanupRuntime.Audit))
          (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
      (@Except.error CWE.IncompleteCleanupRuntime.Failure
        (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat)
        CWE.IncompleteCleanupRuntime.Failure.unknownBody))
    (@Eq (List CWE.IncompleteCleanupRuntime.Diagnostic)
      (@Prod.snd
        (Except CWE.IncompleteCleanupRuntime.Failure
          (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
        (List CWE.IncompleteCleanupRuntime.Diagnostic)
        (CWE.IncompleteCleanupRuntime.observeLiteral
          (CWE.IncompleteCleanupExamples.workflow
            (CWE.IncompleteCleanupRuntime.Code.mk (@none (List CWE.IncompleteCleanupRuntime.Step)))
            CWE.IncompleteCleanupExamples.environment
            (CWE.IncompleteCleanupExamples.inputs
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.nil CWE.IncompleteCleanupRuntime.Audit))
          (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
      (@List.cons CWE.IncompleteCleanupRuntime.Diagnostic
        (CWE.IncompleteCleanupRuntime.Diagnostic.mk CWE.IncompleteCleanupRuntime.Inspection.literal
          (@OfNat.ofNat Nat 2 (instOfNatNat 2)) CWE.IncompleteCleanupRuntime.Failure.unknownBody)
        (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic))))
) :=
CWE.IncompleteCleanupExamples.unknown_body_is_retained_in_runtime_and_inspection_diagnostics

theorem incomplete_cleanup_literal_omission_requires_no_multistep_routine : (
@CWE.IncompleteCleanup
  CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.noRoutineLiteral
  CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 8 (instOfNatNat 8))
) :=
CWE.IncompleteCleanupExamples.literal_omission_requires_no_multistep_routine

theorem incomplete_cleanup_no_executed_cleanup_stage_does_not_establish_the_relationship_refinement : (
Not
  (@CWE.IncompleteMultistepCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer
    Nat CWE.IncompleteCleanupRuntime.Information CWE.IncompleteCleanupExamples.noRoutineNote
    (@OfNat.ofNat Nat 8 (instOfNatNat 8)))
) :=
CWE.IncompleteCleanupExamples.no_executed_cleanup_stage_does_not_establish_the_relationship_refinement

theorem incomplete_cleanup_literal_cleanup_does_not_require_sensitivity_or_multistep_evidence : (
And
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat
    CWE.IncompleteCleanupExamples.literalWithoutSensitivity CWE.IncompleteCleanupExamples.pointer
    (@OfNat.ofNat Nat 10 (instOfNatNat 10)))
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.literalWithoutProcess
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 10 (instOfNatNat 10)))
) :=
CWE.IncompleteCleanupExamples.literal_cleanup_does_not_require_sensitivity_or_multistep_evidence

theorem incomplete_cleanup_unknown_sensitive_data_or_process_is_an_explicit_refinement_error : (
And
  (@Eq
    (Except CWE.IncompleteCleanupRuntime.Failure
      (CWE.MultistepSupportingCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer
        Nat CWE.IncompleteCleanupRuntime.Information))
    (@Prod.fst
      (Except CWE.IncompleteCleanupRuntime.Failure
        (CWE.MultistepSupportingCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage
          CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupRuntime.Information))
      (List CWE.IncompleteCleanupRuntime.Diagnostic)
      (CWE.IncompleteCleanupRuntime.observeMultistep
        (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.omittedErase
          CWE.IncompleteCleanupExamples.missingSensitivity
          (CWE.IncompleteCleanupExamples.inputs
            (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
              (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
          (@List.nil CWE.IncompleteCleanupRuntime.Audit))
        (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
    (@Except.error CWE.IncompleteCleanupRuntime.Failure
      (CWE.MultistepSupportingCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer
        Nat CWE.IncompleteCleanupRuntime.Information)
      CWE.IncompleteCleanupRuntime.Failure.unknownSensitivity))
  (And
    (@Eq
      (Except CWE.IncompleteCleanupRuntime.Failure
        (CWE.MultistepSupportingCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage
          CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupRuntime.Information))
      (@Prod.fst
        (Except CWE.IncompleteCleanupRuntime.Failure
          (CWE.MultistepSupportingCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage
            CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupRuntime.Information))
        (List CWE.IncompleteCleanupRuntime.Diagnostic)
        (CWE.IncompleteCleanupRuntime.observeMultistep
          (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.omittedErase
            CWE.IncompleteCleanupExamples.missingProcess
            (CWE.IncompleteCleanupExamples.inputs
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.nil CWE.IncompleteCleanupRuntime.Audit))
          (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
      (@Except.error CWE.IncompleteCleanupRuntime.Failure
        (CWE.MultistepSupportingCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage
          CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupRuntime.Information)
        CWE.IncompleteCleanupRuntime.Failure.unknownProcess))
    (@Eq (List CWE.IncompleteCleanupRuntime.Diagnostic)
      (@Prod.snd
        (Except CWE.IncompleteCleanupRuntime.Failure
          (CWE.MultistepSupportingCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage
            CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupRuntime.Information))
        (List CWE.IncompleteCleanupRuntime.Diagnostic)
        (CWE.IncompleteCleanupRuntime.observeMultistep
          (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.omittedErase
            CWE.IncompleteCleanupExamples.missingSensitivity
            (CWE.IncompleteCleanupExamples.inputs
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.nil CWE.IncompleteCleanupRuntime.Audit))
          (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
      (@List.cons CWE.IncompleteCleanupRuntime.Diagnostic
        (CWE.IncompleteCleanupRuntime.Diagnostic.mk CWE.IncompleteCleanupRuntime.Inspection.multistep
          (@OfNat.ofNat Nat 2 (instOfNatNat 2)) CWE.IncompleteCleanupRuntime.Failure.unknownSensitivity)
        (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic))))
) :=
CWE.IncompleteCleanupExamples.unknown_sensitive_data_or_process_is_an_explicit_refinement_error

theorem incomplete_cleanup_partial_erasure_and_omitted_release_are_distinct_literal_defects : (
And
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.partialLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 12 (instOfNatNat 12)))
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.releaseOmittedLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 10 (instOfNatNat 10)))
) :=
CWE.IncompleteCleanupExamples.partial_erasure_and_omitted_release_are_distinct_literal_defects

theorem incomplete_cleanup_positively_known_cleanup_failures_preserve_literal_defects : (
And
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.reversedLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 10 (instOfNatNat 10)))
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.oversizedLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 10 (instOfNatNat 10)))
) :=
CWE.IncompleteCleanupExamples.positively_known_cleanup_failures_preserve_literal_defects

theorem incomplete_cleanup_equal_final_zero_bytes_do_not_replace_actual_required_erasure : (
And
  (@Eq (Option Bool)
    (@CWE.SupportingResourceCleanup.completedAsRequired CWE.IncompleteCleanupRuntime.Pointer Nat
      CWE.IncompleteCleanupExamples.zeroSafeLiteral CWE.IncompleteCleanupExamples.pointer
      (@OfNat.ofNat Nat 12 (instOfNatNat 12)))
    (@some Bool true))
  (And
    (@Eq (Option Bool)
      (@CWE.SupportingResourceCleanup.completedAsRequired CWE.IncompleteCleanupRuntime.Pointer Nat
        CWE.IncompleteCleanupExamples.zeroOmittedLiteral CWE.IncompleteCleanupExamples.pointer
        (@OfNat.ofNat Nat 10 (instOfNatNat 10)))
      (@some Bool false))
    (@Eq (Option (Prod (List Int) Bool))
      (@Option.map CWE.TypedResourceProtocol.Resource (Prod (List Int) Bool)
        (fun resource => @Prod.mk (List Int) Bool resource.words resource.live)
        (CWE.TypedResourceProtocol.lookupAddress
          (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.safeCode
                      CWE.IncompleteCleanupExamples.environment
                      (CWE.IncompleteCleanupExamples.inputs
                        (@List.cons Int (@OfNat.ofNat Int 0 (@instOfNat 0))
                          (@List.cons Int (@OfNat.ofNat Int 0 (@instOfNat 0)) (@List.nil Int))))
                      (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.resource.heap.resources
          (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
      (@Option.map CWE.TypedResourceProtocol.Resource (Prod (List Int) Bool)
        (fun resource => @Prod.mk (List Int) Bool resource.words resource.live)
        (CWE.TypedResourceProtocol.lookupAddress
          (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.omittedErase
                      CWE.IncompleteCleanupExamples.environment
                      (CWE.IncompleteCleanupExamples.inputs
                        (@List.cons Int (@OfNat.ofNat Int 0 (@instOfNat 0))
                          (@List.cons Int (@OfNat.ofNat Int 0 (@instOfNat 0)) (@List.nil Int))))
                      (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.resource.heap.resources
          (@OfNat.ofNat Nat 0 (instOfNatNat 0))))))
) :=
CWE.IncompleteCleanupExamples.equal_final_zero_bytes_do_not_replace_actual_required_erasure

theorem incomplete_cleanup_overwriting_the_same_numeric_word_removes_original_information : (
Not
  (@CWE.IncompleteMultistepCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer
    Nat CWE.IncompleteCleanupRuntime.Information CWE.IncompleteCleanupExamples.zeroSafeNote
    (@OfNat.ofNat Nat 12 (instOfNatNat 12)))
) :=
CWE.IncompleteCleanupExamples.overwriting_the_same_numeric_word_removes_original_information

theorem incomplete_cleanup_address_reuse_uses_newest_backing_without_changing_historical_fact : (
And
  (@Eq (Option (Prod Nat (Prod (List Int) Bool)))
    (@Option.map CWE.TypedResourceProtocol.Resource (Prod Nat (Prod (List Int) Bool))
      (fun resource =>
        @Prod.mk Nat (Prod (List Int) Bool) resource.lifetime (@Prod.mk (List Int) Bool resource.words resource.live))
      (CWE.TypedResourceProtocol.lookupAddress CWE.IncompleteCleanupExamples.reuse.result.state.resource.heap.resources
        (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
    (@some (Prod Nat (Prod (List Int) Bool))
      (@Prod.mk Nat (Prod (List Int) Bool) (@OfNat.ofNat Nat 2 (instOfNatNat 2))
        (@Prod.mk (List Int) Bool
          (@List.cons Int (@OfNat.ofNat Int 0 (@instOfNat 0))
            (@List.cons Int (@OfNat.ofNat Int 0 (@instOfNat 0)) (@List.nil Int)))
          true))))
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.reusedHistoricalLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 10 (instOfNatNat 10)))
) :=
CWE.IncompleteCleanupExamples.address_reuse_uses_newest_backing_without_changing_historical_fact

theorem incomplete_cleanup_later_host_metadata_does_not_reinterpret_original_obligation : (
@CWE.IncompleteCleanup
  CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.originalDeclarationLiteral
  CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 10 (instOfNatNat 10))
) :=
CWE.IncompleteCleanupExamples.later_host_metadata_does_not_reinterpret_original_obligation

theorem incomplete_cleanup_allocation_without_actual_use_is_not_459 : (
Not
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.unusedLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 6 (instOfNatNat 6)))
) :=
CWE.IncompleteCleanupExamples.allocation_without_actual_use_is_not_459

theorem incomplete_cleanup_still_needed_resource_has_no_fabricated_cleanup_deadline : (
And
  (@Eq
    (Except CWE.IncompleteCleanupRuntime.Failure
      (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
    (@Prod.fst
      (Except CWE.IncompleteCleanupRuntime.Failure
        (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
      (List CWE.IncompleteCleanupRuntime.Diagnostic)
      (CWE.IncompleteCleanupRuntime.observeLiteral
        (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.safeCode
          CWE.IncompleteCleanupExamples.environment
          (@List.cons CWE.IncompleteCleanupRuntime.Input
            (CWE.IncompleteCleanupRuntime.Input.acquire (@OfNat.ofNat Nat 1 (instOfNatNat 1))
              (@OfNat.ofNat Nat 11 (instOfNatNat 11)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (@OfNat.ofNat Nat 2 (instOfNatNat 2))
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.cons CWE.IncompleteCleanupRuntime.Input
              (CWE.IncompleteCleanupRuntime.Input.use (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
              (@List.nil CWE.IncompleteCleanupRuntime.Input)))
          (@List.nil CWE.IncompleteCleanupRuntime.Audit))
        (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
    (@Except.error CWE.IncompleteCleanupRuntime.Failure
      (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat)
      CWE.IncompleteCleanupRuntime.Failure.notCleanupBoundary))
  (@Eq (List CWE.IncompleteCleanupRuntime.Diagnostic)
    (@Prod.snd
      (Except CWE.IncompleteCleanupRuntime.Failure
        (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
      (List CWE.IncompleteCleanupRuntime.Diagnostic)
      (CWE.IncompleteCleanupRuntime.observeLiteral
        (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.safeCode
          CWE.IncompleteCleanupExamples.environment
          (@List.cons CWE.IncompleteCleanupRuntime.Input
            (CWE.IncompleteCleanupRuntime.Input.acquire (@OfNat.ofNat Nat 1 (instOfNatNat 1))
              (@OfNat.ofNat Nat 11 (instOfNatNat 11)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
              (@OfNat.ofNat Nat 2 (instOfNatNat 2))
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.cons CWE.IncompleteCleanupRuntime.Input
              (CWE.IncompleteCleanupRuntime.Input.unknownBoundary (@OfNat.ofNat Nat 1 (instOfNatNat 1)))
              (@List.nil CWE.IncompleteCleanupRuntime.Input)))
          (@List.nil CWE.IncompleteCleanupRuntime.Audit))
        (@OfNat.ofNat Nat 1 (instOfNatNat 1)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
    (@List.cons CWE.IncompleteCleanupRuntime.Diagnostic
      (CWE.IncompleteCleanupRuntime.Diagnostic.mk CWE.IncompleteCleanupRuntime.Inspection.literal
        (@OfNat.ofNat Nat 1 (instOfNatNat 1)) CWE.IncompleteCleanupRuntime.Failure.notCleanupBoundary)
      (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
) :=
CWE.IncompleteCleanupExamples.still_needed_resource_has_no_fabricated_cleanup_deadline

theorem incomplete_cleanup_ordinary_permanent_resource_is_outside_literal_supporting_role : (
Not
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.permanentLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 8 (instOfNatNat 8)))
) :=
CWE.IncompleteCleanupExamples.ordinary_permanent_resource_is_outside_literal_supporting_role

theorem incomplete_cleanup_ordered_audit_and_preexisting_inspection_errors_are_retained : (
And
  (@Eq Nat
    (@List.length CWE.IncompleteCleanupRuntime.Audit
      (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.reversed
            CWE.IncompleteCleanupExamples.environment
            (CWE.IncompleteCleanupExamples.inputs
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.cons CWE.IncompleteCleanupRuntime.Audit CWE.IncompleteCleanupExamples.initialAudit
              (@List.nil CWE.IncompleteCleanupRuntime.Audit))).result.history)
    (@OfNat.ofNat Nat 4 (instOfNatNat 4)))
  (And
    (@Eq (Option CWE.IncompleteCleanupRuntime.Audit)
      (@getElem? (List CWE.IncompleteCleanupRuntime.Audit) Nat CWE.IncompleteCleanupRuntime.Audit
        (fun as i => @LT.lt Nat instLTNat i (@List.length CWE.IncompleteCleanupRuntime.Audit as))
        (@List.instGetElem?NatLtLength CWE.IncompleteCleanupRuntime.Audit)
        (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.reversed
              CWE.IncompleteCleanupExamples.environment
              (CWE.IncompleteCleanupExamples.inputs
                (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                  (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
              (@List.cons CWE.IncompleteCleanupRuntime.Audit CWE.IncompleteCleanupExamples.initialAudit
                (@List.nil CWE.IncompleteCleanupRuntime.Audit))).result.history
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
      (@some CWE.IncompleteCleanupRuntime.Audit CWE.IncompleteCleanupExamples.initialAudit))
    (And
      (@Eq (Option (List CWE.IncompleteCleanupRuntime.SummaryEvent))
        (@Option.map CWE.IncompleteCleanupRuntime.Audit (List CWE.IncompleteCleanupRuntime.SummaryEvent)
          (fun audit => (@CWE.AuditedEvaluation.Audit.outcome CWE.IncompleteCleanupRuntime.Summary audit).trace)
          (@getElem? (List CWE.IncompleteCleanupRuntime.Audit) Nat CWE.IncompleteCleanupRuntime.Audit
            (fun as i => @LT.lt Nat instLTNat i (@List.length CWE.IncompleteCleanupRuntime.Audit as))
            (@List.instGetElem?NatLtLength CWE.IncompleteCleanupRuntime.Audit)
            (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.reversed
                  CWE.IncompleteCleanupExamples.environment
                  (CWE.IncompleteCleanupExamples.inputs
                    (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                      (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
                  (@List.cons CWE.IncompleteCleanupRuntime.Audit CWE.IncompleteCleanupExamples.initialAudit
                    (@List.nil CWE.IncompleteCleanupRuntime.Audit))).result.history
            (@OfNat.ofNat Nat 3 (instOfNatNat 3))))
        (@some (List CWE.IncompleteCleanupRuntime.SummaryEvent)
          (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent CWE.IncompleteCleanupRuntime.SummaryEvent.attempt
            (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent CWE.IncompleteCleanupRuntime.SummaryEvent.acquired
              (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent CWE.IncompleteCleanupRuntime.SummaryEvent.attempt
                (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent
                  (CWE.IncompleteCleanupRuntime.SummaryEvent.used (@OfNat.ofNat Nat 0 (instOfNatNat 0)))
                  (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent
                    CWE.IncompleteCleanupRuntime.SummaryEvent.attempt
                    (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent
                      CWE.IncompleteCleanupRuntime.SummaryEvent.started
                      (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent
                        (CWE.IncompleteCleanupRuntime.SummaryEvent.stage CWE.IncompleteCleanupRuntime.Step.release)
                        (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent
                          (CWE.IncompleteCleanupRuntime.SummaryEvent.completed
                            CWE.IncompleteCleanupRuntime.Step.release)
                          (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent
                            (CWE.IncompleteCleanupRuntime.SummaryEvent.stage
                              (CWE.IncompleteCleanupRuntime.Step.erase CWE.IncompleteCleanupOperations.Erasure.full))
                            (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent
                              (CWE.IncompleteCleanupRuntime.SummaryEvent.error
                                (CWE.IncompleteCleanupRuntime.Failure.primitive
                                  (CWE.ResourceClearingRuntime.Failure.heap
                                    CWE.TypedResourceProtocol.Failure.released)))
                              (@List.cons CWE.IncompleteCleanupRuntime.SummaryEvent
                                (CWE.IncompleteCleanupRuntime.SummaryEvent.ended (@OfNat.ofNat Nat 2 (instOfNatNat 2)))
                                (@List.nil CWE.IncompleteCleanupRuntime.SummaryEvent))))))))))))))
      (@Eq (List CWE.IncompleteCleanupRuntime.Diagnostic)
        (@Prod.snd
          (Except CWE.IncompleteCleanupRuntime.Failure
            (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
          (List CWE.IncompleteCleanupRuntime.Diagnostic)
          (CWE.IncompleteCleanupRuntime.observeLiteral
            (CWE.IncompleteCleanupExamples.workflow
              (CWE.IncompleteCleanupRuntime.Code.mk (@none (List CWE.IncompleteCleanupRuntime.Step)))
              CWE.IncompleteCleanupExamples.environment
              (CWE.IncompleteCleanupExamples.inputs
                (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                  (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
              (@List.nil CWE.IncompleteCleanupRuntime.Audit))
            (@OfNat.ofNat Nat 2 (instOfNatNat 2))
            (@List.cons CWE.IncompleteCleanupRuntime.Diagnostic CWE.IncompleteCleanupExamples.initialDiagnostic
              (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic))))
        (@List.cons CWE.IncompleteCleanupRuntime.Diagnostic CWE.IncompleteCleanupExamples.initialDiagnostic
          (@List.cons CWE.IncompleteCleanupRuntime.Diagnostic
            (CWE.IncompleteCleanupRuntime.Diagnostic.mk CWE.IncompleteCleanupRuntime.Inspection.literal
              (@OfNat.ofNat Nat 2 (instOfNatNat 2)) CWE.IncompleteCleanupRuntime.Failure.unknownBody)
            (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic))))))
) :=
CWE.IncompleteCleanupExamples.ordered_audit_and_preexisting_inspection_errors_are_retained

theorem incomplete_cleanup_actual_release_makes_required_same_lifetime_erasure_impossible : (
@CWE.IncompleteMultistepCleanup
  Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer Nat
  CWE.IncompleteCleanupRuntime.Information CWE.IncompleteCleanupExamples.reversedNote
  (@OfNat.ofNat Nat 10 (instOfNatNat 10))
) :=
CWE.IncompleteCleanupExamples.actual_release_makes_required_same_lifetime_erasure_impossible

theorem incomplete_cleanup_handler_error_does_not_invent_missing_already_completed_cleanup : (
And
  (@Eq (Option CWE.IncompleteCleanupRuntime.Failure)
    (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.completedWithoutReturn
            CWE.IncompleteCleanupExamples.environment
            (CWE.IncompleteCleanupExamples.inputs
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.failure
    (@some CWE.IncompleteCleanupRuntime.Failure CWE.IncompleteCleanupRuntime.Failure.unterminated))
  (And
    (@Eq (Option Bool)
      (@CWE.SupportingResourceCleanup.completedAsRequired CWE.IncompleteCleanupRuntime.Pointer Nat
        CWE.IncompleteCleanupExamples.completedWithoutReturnLiteral CWE.IncompleteCleanupExamples.pointer
        (@OfNat.ofNat Nat 11 (instOfNatNat 11)))
      (@some Bool true))
    (Not
      (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat
        CWE.IncompleteCleanupExamples.completedWithoutReturnLiteral CWE.IncompleteCleanupExamples.pointer
        (@OfNat.ofNat Nat 11 (instOfNatNat 11)))))
) :=
CWE.IncompleteCleanupExamples.handler_error_does_not_invent_missing_already_completed_cleanup

theorem incomplete_cleanup_successful_return_retains_stopped_suffix_without_inventing_its_errors : (
And
  (@Eq (Option CWE.IncompleteCleanupRuntime.Failure)
    (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.explicitSuffix
            CWE.IncompleteCleanupExamples.environment
            (CWE.IncompleteCleanupExamples.inputs
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.failure
    (@none CWE.IncompleteCleanupRuntime.Failure))
  (@Eq (List CWE.IncompleteCleanupRuntime.Step)
    (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.explicitSuffix
            CWE.IncompleteCleanupExamples.environment
            (CWE.IncompleteCleanupExamples.inputs
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.pending
    (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.unsupported
      (@List.nil CWE.IncompleteCleanupRuntime.Step)))
) :=
CWE.IncompleteCleanupExamples.successful_return_retains_stopped_suffix_without_inventing_its_errors

theorem incomplete_cleanup_first_error_blocks_later_host_effects_and_audit_replacement : (
And
  (@Eq (Option CWE.IncompleteCleanupRuntime.Failure)
    CWE.IncompleteCleanupExamples.failedThenContinued.result.state.failure
    (@some CWE.IncompleteCleanupRuntime.Failure
      (CWE.IncompleteCleanupRuntime.Failure.primitive
        (CWE.ResourceClearingRuntime.Failure.heap CWE.TypedResourceProtocol.Failure.released))))
  (And
    (@Eq Nat CWE.IncompleteCleanupExamples.failedThenContinued.result.state.resource.heap.nextLifetime
      (@OfNat.ofNat Nat 2 (instOfNatNat 2)))
    (And
      (@Eq Nat
        (@List.length CWE.IncompleteCleanupRuntime.Audit
          CWE.IncompleteCleanupExamples.failedThenContinued.result.history)
        (@OfNat.ofNat Nat 3 (instOfNatNat 3)))
      (@Eq
        (Except CWE.IncompleteCleanupRuntime.Failure
          (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
        (@Prod.fst
          (Except CWE.IncompleteCleanupRuntime.Failure
            (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
          (List CWE.IncompleteCleanupRuntime.Diagnostic)
          (CWE.IncompleteCleanupRuntime.observeLiteral CWE.IncompleteCleanupExamples.failedThenContinued
            (@OfNat.ofNat Nat 3 (instOfNatNat 3)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
        (@Except.error CWE.IncompleteCleanupRuntime.Failure
          (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat)
          CWE.IncompleteCleanupRuntime.Failure.notCleanupBoundary))))
) :=
CWE.IncompleteCleanupExamples.first_error_blocks_later_host_effects_and_audit_replacement

theorem incomplete_cleanup_unknown_or_ambiguous_host_metadata_never_allocates_a_fabricated_resource : (
And
  (@Eq (Option CWE.IncompleteCleanupRuntime.Failure)
    (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.safeCode
            (CWE.IncompleteCleanupRuntime.Environment.mk
              (@none (List (Prod Nat CWE.IncompleteCleanupRuntime.Declaration))))
            (@List.cons CWE.IncompleteCleanupRuntime.Input
              (CWE.IncompleteCleanupRuntime.Input.acquire (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                (@OfNat.ofNat Nat 11 (instOfNatNat 11)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                  (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
              (@List.nil CWE.IncompleteCleanupRuntime.Input))
            (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.failure
    (@some CWE.IncompleteCleanupRuntime.Failure CWE.IncompleteCleanupRuntime.Failure.unknownDeclarations))
  (And
    (@Eq (Option CWE.IncompleteCleanupRuntime.Failure)
      (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.safeCode
              (CWE.IncompleteCleanupRuntime.Environment.mk
                (@some (List (Prod Nat CWE.IncompleteCleanupRuntime.Declaration))
                  (@List.cons (Prod Nat CWE.IncompleteCleanupRuntime.Declaration)
                    (@Prod.mk Nat CWE.IncompleteCleanupRuntime.Declaration (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                      CWE.IncompleteCleanupExamples.declaration)
                    (@List.cons (Prod Nat CWE.IncompleteCleanupRuntime.Declaration)
                      (@Prod.mk Nat CWE.IncompleteCleanupRuntime.Declaration (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                        CWE.IncompleteCleanupExamples.declaration)
                      (@List.nil (Prod Nat CWE.IncompleteCleanupRuntime.Declaration))))))
              (@List.cons CWE.IncompleteCleanupRuntime.Input
                (CWE.IncompleteCleanupRuntime.Input.acquire (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                  (@OfNat.ofNat Nat 11 (instOfNatNat 11)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                  (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                  (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                    (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
                (@List.nil CWE.IncompleteCleanupRuntime.Input))
              (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.failure
      (@some CWE.IncompleteCleanupRuntime.Failure CWE.IncompleteCleanupRuntime.Failure.ambiguousDeclaration))
    (@Eq Nat
      (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.safeCode
                  (CWE.IncompleteCleanupRuntime.Environment.mk
                    (@none (List (Prod Nat CWE.IncompleteCleanupRuntime.Declaration))))
                  (@List.cons CWE.IncompleteCleanupRuntime.Input
                    (CWE.IncompleteCleanupRuntime.Input.acquire (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                      (@OfNat.ofNat Nat 11 (instOfNatNat 11)) (@OfNat.ofNat Nat 0 (instOfNatNat 0))
                      (@OfNat.ofNat Nat 2 (instOfNatNat 2))
                      (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                        (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
                    (@List.nil CWE.IncompleteCleanupRuntime.Input))
                  (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.resource.heap.nextLifetime
      (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
) :=
CWE.IncompleteCleanupExamples.unknown_or_ambiguous_host_metadata_never_allocates_a_fabricated_resource

theorem incomplete_cleanup_ambiguous_sensitivity_remains_an_error_even_if_values_agree : (
@Eq
  (Except CWE.IncompleteCleanupRuntime.Failure
    (CWE.MultistepSupportingCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer
      Nat CWE.IncompleteCleanupRuntime.Information))
  (@Prod.fst
    (Except CWE.IncompleteCleanupRuntime.Failure
      (CWE.MultistepSupportingCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer
        Nat CWE.IncompleteCleanupRuntime.Information))
    (List CWE.IncompleteCleanupRuntime.Diagnostic)
    (CWE.IncompleteCleanupRuntime.observeMultistep
      (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.omittedErase
        (CWE.IncompleteCleanupRuntime.Environment.mk
          (@some (List (Prod Nat CWE.IncompleteCleanupRuntime.Declaration))
            (@List.cons (Prod Nat CWE.IncompleteCleanupRuntime.Declaration)
              (@Prod.mk Nat CWE.IncompleteCleanupRuntime.Declaration (@OfNat.ofNat Nat 1 (instOfNatNat 1))
                (let __src := CWE.IncompleteCleanupExamples.declaration;
                CWE.IncompleteCleanupRuntime.Declaration.mk __src.role __src.obligation __src.process
                  (@some (List (Prod Int Bool))
                    (@List.cons (Prod Int Bool) (@Prod.mk Int Bool (@OfNat.ofNat Int 7 (@instOfNat 7)) true)
                      (@List.cons (Prod Int Bool) (@Prod.mk Int Bool (@OfNat.ofNat Int 7 (@instOfNat 7)) true)
                        (@List.cons (Prod Int Bool) (@Prod.mk Int Bool (@OfNat.ofNat Int 8 (@instOfNat 8)) false)
                          (@List.nil (Prod Int Bool))))))))
              (@List.nil (Prod Nat CWE.IncompleteCleanupRuntime.Declaration)))))
        (CWE.IncompleteCleanupExamples.inputs
          (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
            (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
        (@List.nil CWE.IncompleteCleanupRuntime.Audit))
      (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
  (@Except.error CWE.IncompleteCleanupRuntime.Failure
    (CWE.MultistepSupportingCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer
      Nat CWE.IncompleteCleanupRuntime.Information)
    CWE.IncompleteCleanupRuntime.Failure.ambiguousSensitivity)
) :=
CWE.IncompleteCleanupExamples.ambiguous_sensitivity_remains_an_error_even_if_values_agree

theorem incomplete_cleanup_unsupported_source_is_an_explicit_error_with_full_stopped_suffix : (
And
  (@Eq (Option CWE.IncompleteCleanupRuntime.Failure)
    (CWE.IncompleteCleanupExamples.workflow
            (CWE.IncompleteCleanupRuntime.Code.mk
              (@some (List CWE.IncompleteCleanupRuntime.Step)
                (@List.cons CWE.IncompleteCleanupRuntime.Step
                  (CWE.IncompleteCleanupRuntime.Step.erase
                    (CWE.IncompleteCleanupOperations.Erasure.prefix (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
                  (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.unsupported
                    (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.release
                      (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.finish
                        (@List.nil CWE.IncompleteCleanupRuntime.Step)))))))
            CWE.IncompleteCleanupExamples.environment
            (CWE.IncompleteCleanupExamples.inputs
              (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
            (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.failure
    (@some CWE.IncompleteCleanupRuntime.Failure CWE.IncompleteCleanupRuntime.Failure.unsupported))
  (And
    (@Eq (List CWE.IncompleteCleanupRuntime.Step)
      (CWE.IncompleteCleanupExamples.workflow
              (CWE.IncompleteCleanupRuntime.Code.mk
                (@some (List CWE.IncompleteCleanupRuntime.Step)
                  (@List.cons CWE.IncompleteCleanupRuntime.Step
                    (CWE.IncompleteCleanupRuntime.Step.erase
                      (CWE.IncompleteCleanupOperations.Erasure.prefix (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
                    (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.unsupported
                      (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.release
                        (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.finish
                          (@List.nil CWE.IncompleteCleanupRuntime.Step)))))))
              CWE.IncompleteCleanupExamples.environment
              (CWE.IncompleteCleanupExamples.inputs
                (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                  (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
              (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.pending
      (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.unsupported
        (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.release
          (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.finish
            (@List.nil CWE.IncompleteCleanupRuntime.Step)))))
    (And
      (@Eq (Option (Prod (List Int) Bool))
        (@Option.map CWE.TypedResourceProtocol.Resource (Prod (List Int) Bool)
          (fun resource => @Prod.mk (List Int) Bool resource.words resource.live)
          (CWE.TypedResourceProtocol.lookupAddress
            (CWE.IncompleteCleanupExamples.workflow
                        (CWE.IncompleteCleanupRuntime.Code.mk
                          (@some (List CWE.IncompleteCleanupRuntime.Step)
                            (@List.cons CWE.IncompleteCleanupRuntime.Step
                              (CWE.IncompleteCleanupRuntime.Step.erase
                                (CWE.IncompleteCleanupOperations.Erasure.prefix (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
                              (@List.cons CWE.IncompleteCleanupRuntime.Step
                                CWE.IncompleteCleanupRuntime.Step.unsupported
                                (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.release
                                  (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.finish
                                    (@List.nil CWE.IncompleteCleanupRuntime.Step)))))))
                        CWE.IncompleteCleanupExamples.environment
                        (CWE.IncompleteCleanupExamples.inputs
                          (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                            (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
                        (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.resource.heap.resources
            (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
        (@some (Prod (List Int) Bool)
          (@Prod.mk (List Int) Bool
            (@List.cons Int (@OfNat.ofNat Int 0 (@instOfNat 0))
              (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int)))
            true)))
      (@Eq
        (Except CWE.IncompleteCleanupRuntime.Failure
          (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
        (@Prod.fst
          (Except CWE.IncompleteCleanupRuntime.Failure
            (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
          (List CWE.IncompleteCleanupRuntime.Diagnostic)
          (CWE.IncompleteCleanupRuntime.observeLiteral
            (CWE.IncompleteCleanupExamples.workflow
              (CWE.IncompleteCleanupRuntime.Code.mk
                (@some (List CWE.IncompleteCleanupRuntime.Step)
                  (@List.cons CWE.IncompleteCleanupRuntime.Step
                    (CWE.IncompleteCleanupRuntime.Step.erase
                      (CWE.IncompleteCleanupOperations.Erasure.prefix (@OfNat.ofNat Nat 1 (instOfNatNat 1))))
                    (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.unsupported
                      (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.release
                        (@List.cons CWE.IncompleteCleanupRuntime.Step CWE.IncompleteCleanupRuntime.Step.finish
                          (@List.nil CWE.IncompleteCleanupRuntime.Step)))))))
              CWE.IncompleteCleanupExamples.environment
              (CWE.IncompleteCleanupExamples.inputs
                (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
                  (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int))))
              (@List.nil CWE.IncompleteCleanupRuntime.Audit))
            (@OfNat.ofNat Nat 2 (instOfNatNat 2)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
        (@Except.error CWE.IncompleteCleanupRuntime.Failure
          (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat)
          CWE.IncompleteCleanupRuntime.Failure.unsupported))))
) :=
CWE.IncompleteCleanupExamples.unsupported_source_is_an_explicit_error_with_full_stopped_suffix

theorem incomplete_cleanup_using_one_public_field_still_requires_removing_other_sensitive_resource_data : (
And
  (@CWE.IncompleteMultistepCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer
    Nat CWE.IncompleteCleanupRuntime.Information CWE.IncompleteCleanupExamples.unreadSensitiveCellNote
    (@OfNat.ofNat Nat 10 (instOfNatNat 10)))
  (@Eq Nat
    (@List.length CWE.TypedResourceProtocol.EventRecord
      (CWE.IncompleteCleanupExamples.workflow CWE.IncompleteCleanupExamples.omittedErase
                  CWE.IncompleteCleanupExamples.environment
                  (CWE.IncompleteCleanupExamples.inputs
                    (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8))
                      (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7)) (@List.nil Int))))
                  (@List.nil CWE.IncompleteCleanupRuntime.Audit)).result.state.resource.heap.events)
    (@OfNat.ofNat Nat 3 (instOfNatNat 3)))
) :=
CWE.IncompleteCleanupExamples.using_one_public_field_still_requires_removing_other_sensitive_resource_data

theorem incomplete_cleanup_completed_erasure_survives_retry_without_revoking_prior_incomplete_release : (
And
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.retryOriginalLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 10 (instOfNatNat 10)))
  (And
    (@Eq (Option Bool)
      (@CWE.SupportingResourceCleanup.completedAsRequired CWE.IncompleteCleanupRuntime.Pointer Nat
        CWE.IncompleteCleanupExamples.retryCompletedLiteral CWE.IncompleteCleanupExamples.pointer
        (@OfNat.ofNat Nat 17 (instOfNatNat 17)))
      (@some Bool true))
    (Not
      (@CWE.IncompleteMultistepCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage
        CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupRuntime.Information
        CWE.IncompleteCleanupExamples.retryCompletedNote (@OfNat.ofNat Nat 17 (instOfNatNat 17)))))
) :=
CWE.IncompleteCleanupExamples.completed_erasure_survives_retry_without_revoking_prior_incomplete_release

theorem incomplete_cleanup_another_pointer_erasure_never_satisfies_this_resource_obligation : (
And
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.isolatedLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 23 (instOfNatNat 23)))
  (@CWE.IncompleteMultistepCleanup Nat CWE.IncompleteCleanupRuntime.CleanupStage CWE.IncompleteCleanupRuntime.Pointer
    Nat CWE.IncompleteCleanupRuntime.Information CWE.IncompleteCleanupExamples.isolatedNote
    (@OfNat.ofNat Nat 23 (instOfNatNat 23)))
) :=
CWE.IncompleteCleanupExamples.another_pointer_erasure_never_satisfies_this_resource_obligation

theorem incomplete_cleanup_actual_new_use_requires_fresh_cleanup_without_resurrecting_old_same_value_epoch : (
And
  (@CWE.IncompleteCleanup CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupExamples.repeatedUseLiteral
    CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 19 (instOfNatNat 19)))
  (And
    (Not
      (@CWE.MultistepSupportingCleanup.mustRemove Nat CWE.IncompleteCleanupRuntime.CleanupStage
        CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupRuntime.Information
        CWE.IncompleteCleanupExamples.repeatedUseNote (@OfNat.ofNat Nat 19 (instOfNatNat 19))
        CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 19 (instOfNatNat 19))
        (CWE.IncompleteCleanupRuntime.Information.mk (@OfNat.ofNat Nat 1 (instOfNatNat 1))
          (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Int 0 (@instOfNat 0)))))
    (@CWE.MultistepSupportingCleanup.mustRemove Nat CWE.IncompleteCleanupRuntime.CleanupStage
      CWE.IncompleteCleanupRuntime.Pointer Nat CWE.IncompleteCleanupRuntime.Information
      CWE.IncompleteCleanupExamples.repeatedUseNote (@OfNat.ofNat Nat 19 (instOfNatNat 19))
      CWE.IncompleteCleanupExamples.pointer (@OfNat.ofNat Nat 19 (instOfNatNat 19))
      (CWE.IncompleteCleanupRuntime.Information.mk (@OfNat.ofNat Nat 2 (instOfNatNat 2))
        (@OfNat.ofNat Nat 0 (instOfNatNat 0)) (@OfNat.ofNat Int 0 (@instOfNat 0)))))
) :=
CWE.IncompleteCleanupExamples.actual_new_use_requires_fresh_cleanup_without_resurrecting_old_same_value_epoch

theorem incomplete_cleanup_first_error_blocks_even_a_later_cleanup_retry : (
And
  (@Eq (Option CWE.IncompleteCleanupRuntime.Failure) CWE.IncompleteCleanupExamples.failedThenRetry.result.state.failure
    (@some CWE.IncompleteCleanupRuntime.Failure
      (CWE.IncompleteCleanupRuntime.Failure.primitive
        (CWE.ResourceClearingRuntime.Failure.heap CWE.TypedResourceProtocol.Failure.released))))
  (And
    (@Eq Nat
      (@List.length CWE.IncompleteCleanupRuntime.Audit CWE.IncompleteCleanupExamples.failedThenRetry.result.history)
      (@OfNat.ofNat Nat 3 (instOfNatNat 3)))
    (And
      (@Eq
        (Except CWE.IncompleteCleanupRuntime.Failure
          (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
        (@Prod.fst
          (Except CWE.IncompleteCleanupRuntime.Failure
            (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat))
          (List CWE.IncompleteCleanupRuntime.Diagnostic)
          (CWE.IncompleteCleanupRuntime.observeLiteral CWE.IncompleteCleanupExamples.failedThenRetry
            (@OfNat.ofNat Nat 3 (instOfNatNat 3)) (@List.nil CWE.IncompleteCleanupRuntime.Diagnostic)))
        (@Except.error CWE.IncompleteCleanupRuntime.Failure
          (CWE.SupportingResourceCleanup CWE.IncompleteCleanupRuntime.Pointer Nat)
          CWE.IncompleteCleanupRuntime.Failure.notCleanupBoundary))
      (@Eq (Option (Prod (List Int) Bool))
        (@Option.map CWE.TypedResourceProtocol.Resource (Prod (List Int) Bool)
          (fun resource => @Prod.mk (List Int) Bool resource.words resource.live)
          (CWE.TypedResourceProtocol.lookupAddress
            CWE.IncompleteCleanupExamples.failedThenRetry.result.state.resource.heap.resources
            (@OfNat.ofNat Nat 0 (instOfNatNat 0))))
        (@some (Prod (List Int) Bool)
          (@Prod.mk (List Int) Bool
            (@List.cons Int (@OfNat.ofNat Int 7 (@instOfNat 7))
              (@List.cons Int (@OfNat.ofNat Int 8 (@instOfNat 8)) (@List.nil Int)))
            false)))))
) :=
CWE.IncompleteCleanupExamples.first_error_blocks_even_a_later_cleanup_retry

end VulnologyTests.Proofs.IncompleteCleanupExamples
