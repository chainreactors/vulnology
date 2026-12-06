import VulnologyExamples.InputMisinterpretationExamples

namespace VulnologyTests.Proofs.InputMisinterpretationExamples

theorem case_115_independent_specification_identifies_wrong_meaning : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in MisinterpretationOfInput (model (leftReceipt conflicting) lastSpecification) ()
) :=
CWE.InputMisinterpretationExamples.independent_specification_identifies_wrong_meaning

theorem case_115_parser_differential_does_not_identify_which_parser_is_wrong : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in InsufficientlyControlledParserDifferential
      (ParserDifferentialInterpretation.model (known conflicting) (observation conflicting false true none)) () ∧
    ¬ MisinterpretationOfInput (model (leftReceipt conflicting) firstSpecification) () ∧
    ¬ MisinterpretationOfInput (model (rightReceipt conflicting) rightSpecification) ()
) :=
CWE.InputMisinterpretationExamples.parser_differential_does_not_identify_which_parser_is_wrong

theorem case_115_containment_does_not_erase_a_misinterpreted_input : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in (evaluate .checked environment (some conflicting) machine request).2 =
      .completed (known conflicting) (observation conflicting false false (some .securityDisagreement)) ∧
    MisinterpretationOfInput (model (leftReceipt conflicting) lastSpecification) () ∧
    ¬ InterpretationConflict
      (ParserInteractionInterpretation.model (known conflicting)
        (observation conflicting false false (some .securityDisagreement)) ParserInteractionExamples.approved) ()
) :=
CWE.InputMisinterpretationExamples.containment_does_not_erase_a_misinterpreted_input

theorem case_115_harmless_order_difference_is_allowed : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in parse .first normal ≠ parse .last normal ∧
    ¬ MisinterpretationOfInput (model (leftReceipt normal) lastSpecification) ()
) :=
CWE.InputMisinterpretationExamples.harmless_order_difference_is_allowed

theorem case_115_unrelated_field_difference_is_allowed : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput
      (model (leftReceipt [(20, 7), (10, 1), (20, 0)]) lastSpecification) ()
) :=
CWE.InputMisinterpretationExamples.unrelated_field_difference_is_allowed

theorem case_115_actual_rejection_can_be_an_unintended_interpretation : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in MisinterpretationOfInput
      (model ⟨leftKey, left.parser, 7, conflicting, parse .strict conflicting⟩ firstSpecification) ()
) :=
CWE.InputMisinterpretationExamples.actual_rejection_can_be_an_unintended_interpretation

theorem case_115_accepting_input_can_violate_a_rejection_specification : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in MisinterpretationOfInput
      (model (leftReceipt conflicting) { firstSpecification with algorithm := .strict }) ()
) :=
CWE.InputMisinterpretationExamples.accepting_input_can_violate_a_rejection_specification

theorem case_115_missing_field_and_rejected_input_are_distinct : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in project 10 (parse .first [(20, 1), (20, 2)]) = .accepted none ∧
    project 10 (parse .strict [(20, 1), (20, 2)]) = .rejected ∧
    MisinterpretationOfInput
      (model (leftReceipt [(20, 1), (20, 2)]) { firstSpecification with algorithm := .strict }) ()
) :=
CWE.InputMisinterpretationExamples.missing_field_and_rejected_input_are_distinct

theorem case_115_empty_known_input_has_a_real_intended_meaning : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput (model (leftReceipt []) lastSpecification) ()
) :=
CWE.InputMisinterpretationExamples.empty_known_input_has_a_real_intended_meaning

theorem case_115_other_component_policy_cannot_be_borrowed : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput (model (leftReceipt conflicting) rightSpecification) ()
) :=
CWE.InputMisinterpretationExamples.other_component_policy_cannot_be_borrowed

theorem case_115_other_snapshot_policy_cannot_be_borrowed : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput
      (model (leftReceipt conflicting) { lastSpecification with component := (9, 1, 2) }) ()
) :=
CWE.InputMisinterpretationExamples.other_snapshot_policy_cannot_be_borrowed

theorem case_115_other_incarnation_policy_cannot_be_borrowed : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput
      (model (leftReceipt conflicting) { lastSpecification with component := (10, 1, 3) }) ()
) :=
CWE.InputMisinterpretationExamples.other_incarnation_policy_cannot_be_borrowed

theorem case_115_other_parser_revision_policy_cannot_be_borrowed : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput
      (model (leftReceipt conflicting) { lastSpecification with parser := (31, 3) }) ()
) :=
CWE.InputMisinterpretationExamples.other_parser_revision_policy_cannot_be_borrowed

theorem case_115_other_format_policy_cannot_be_borrowed : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput
      (model (leftReceipt conflicting) { lastSpecification with format := 8 }) ()
) :=
CWE.InputMisinterpretationExamples.other_format_policy_cannot_be_borrowed

theorem case_115_two_accepted_meanings_do_not_establish_misinterpretation : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput multipleMeanings ()
) :=
CWE.InputMisinterpretationExamples.two_accepted_meanings_do_not_establish_misinterpretation

theorem case_115_ordinary_error_without_security_relevance_is_excluded : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput irrelevantError ()
) :=
CWE.InputMisinterpretationExamples.ordinary_error_without_security_relevance_is_excluded

theorem case_115_no_intended_meaning_is_not_evidence_of_misinterpretation : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput
      { multipleMeanings with intended := fun _ _ _ _ => False } ()
) :=
CWE.InputMisinterpretationExamples.no_intended_meaning_is_not_evidence_of_misinterpretation

theorem case_115_an_uninterpreted_input_has_no_actual_witness : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ¬ MisinterpretationOfInput
      { model (leftReceipt conflicting) lastSpecification with interprets := fun _ _ _ _ => False } ()
) :=
CWE.InputMisinterpretationExamples.an_uninterpreted_input_has_no_actual_witness

theorem case_115_actual_assessment_is_audited : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.execute 55 (some lastSpecification)
      (evaluate .unchecked environment (some conflicting) machine request).2 audits =
      (.ok true, audits ++ [⟨55, .ok true⟩])
) :=
CWE.InputMisinterpretationExamples.actual_assessment_is_audited

theorem case_115_matching_assessment_is_audited : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.execute 55 (some lastSpecification)
      (evaluate .checked environment (some normal) machine request).2 audits =
      (.ok false, audits ++ [⟨55, .ok false⟩])
) :=
CWE.InputMisinterpretationExamples.matching_assessment_is_audited

theorem case_115_unknown_specification_is_not_a_safe_assessment : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.execute 55 none
      (evaluate .unchecked environment (some conflicting) machine request).2 audits =
      (.error .unknownSpecification, audits ++ [⟨55, .error .unknownSpecification⟩])
) :=
CWE.InputMisinterpretationExamples.unknown_specification_is_not_a_safe_assessment

theorem case_115_unavailable_input_retains_original_failure : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.execute 55 (some lastSpecification)
      (evaluate .unchecked environment none machine request).2 audits =
      (.error (.sourceUnavailable .unknownInput), audits ++ [⟨55, .error (.sourceUnavailable .unknownInput)⟩])
) :=
CWE.InputMisinterpretationExamples.unavailable_input_retains_original_failure

theorem case_115_absent_parse_retains_abort_reason : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.execute 55 (some lastSpecification)
      (evaluate .abortBefore environment (some conflicting) machine request).2 audits =
      (.error (.noParse (some .abortedBeforeParsing)),
       audits ++ [⟨55, .error (.noParse (some .abortedBeforeParsing))⟩])
) :=
CWE.InputMisinterpretationExamples.absent_parse_retains_abort_reason

theorem case_115_forged_parse_receipts_are_rejected : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.execute 55 (some lastSpecification)
      (.completed (known conflicting) (observation normal true true none)) audits =
      (.error .invalidReceipts, audits ++ [⟨55, .error .invalidReceipts⟩])
) :=
CWE.InputMisinterpretationExamples.forged_parse_receipts_are_rejected

theorem case_115_ambiguous_equal_component_keys_are_rejected : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.assess (some lastSpecification)
      (.completed ParserInteractionExamples.sameEntity
        ⟨some (receipts ParserInteractionExamples.sameEntity), false, true, none⟩) =
      .error .ambiguousComponent
) :=
CWE.InputMisinterpretationExamples.ambiguous_equal_component_keys_are_rejected

theorem case_115_missing_component_is_not_substituted : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.assess (some { lastSpecification with component := (10, 3, 2) })
      (evaluate .unchecked environment (some conflicting) machine request).2 =
      .error .missingComponent
) :=
CWE.InputMisinterpretationExamples.missing_component_is_not_substituted

theorem case_115_wrong_parser_revision_is_rejected : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.assess (some { lastSpecification with parser := (31, 3) })
      (evaluate .unchecked environment (some conflicting) machine request).2 =
      .error .unboundSpecification
) :=
CWE.InputMisinterpretationExamples.wrong_parser_revision_is_rejected

theorem case_115_wrong_format_is_rejected : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.assess (some { lastSpecification with format := 8 })
      (evaluate .unchecked environment (some conflicting) machine request).2 =
      .error .unboundSpecification
) :=
CWE.InputMisinterpretationExamples.wrong_format_is_rejected

theorem case_115_right_component_uses_its_own_specification : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.assess (some rightSpecification)
      (evaluate .unchecked environment (some conflicting) machine request).2 = .ok false
) :=
CWE.InputMisinterpretationExamples.right_component_uses_its_own_specification

theorem case_115_contained_input_is_still_misinterpreted : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ParserInputAssessment.assess (some lastSpecification)
      (evaluate .checked environment (some conflicting) machine request).2 = .ok true
) :=
CWE.InputMisinterpretationExamples.contained_input_is_still_misinterpreted

theorem case_115_exact_meaning_characterization : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ∀ receipt specification, MisinterpretationOfInput (model receipt specification) () ↔ Mismatch receipt specification
) :=
CWE.ParserInputInterpretation.misinterpretation_iff

theorem case_115_all_approved_algorithms_exclude_115 : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ∀ component parser format input algorithm field, ¬ MisinterpretationOfInput (model ⟨component, parser, format, input, parse algorithm input⟩ ⟨component, parser, format, algorithm, field⟩) ()
) :=
CWE.ParserInputInterpretation.approved_algorithm_excludes_115

theorem case_115_positive_receipt_assessment_is_exact : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ∀ receipt specification, CWE.ParserInputAssessment.assessReceipt receipt specification = .ok true ↔ MisinterpretationOfInput (model receipt specification) ()
) :=
CWE.ParserInputAssessment.receipt_assessment_iff

theorem case_115_negative_receipt_assessment_is_bound : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ∀ receipt specification, CWE.ParserInputAssessment.assessReceipt receipt specification = .ok false ↔ Bound specification receipt ∧ project specification.field receipt.parsed = project specification.field (parse specification.algorithm receipt.input)
) :=
CWE.ParserInputAssessment.negative_receipt_assessment_requires_bound_agreement

theorem case_115_positive_source_assessment_is_exact : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ∀ specification result, CWE.ParserInputAssessment.assess (some specification) result = .ok true ↔ ∃ receipt, CWE.ParserInputAssessment.observedReceipt specification.component result = .ok receipt ∧ MisinterpretationOfInput (model receipt specification) ()
) :=
CWE.ParserInputAssessment.positive_assessment_iff

theorem case_115_negative_source_assessment_is_bound : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ∀ specification result, CWE.ParserInputAssessment.assess (some specification) result = .ok false ↔ ∃ receipt, CWE.ParserInputAssessment.observedReceipt specification.component result = .ok receipt ∧ Bound specification receipt ∧ project specification.field receipt.parsed = project specification.field (parse specification.algorithm receipt.input)
) :=
CWE.ParserInputAssessment.negative_assessment_iff

theorem case_115_all_assessments_preserve_history : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialExamples CWE.ParserInputInterpretation CWE.InputMisinterpretationExamples in ∀ occurrence specification result history, (CWE.ParserInputAssessment.execute occurrence specification result history).2 = history ++ [⟨occurrence, CWE.ParserInputAssessment.assess specification result⟩]
) :=
CWE.ParserInputAssessment.all_assessments_preserve_history

end VulnologyTests.Proofs.InputMisinterpretationExamples
