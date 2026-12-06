import Vulnology.CWE.ParserInputAssessment
import VulnologyExamples.ParserInteractionExamples

namespace CWE.InputMisinterpretationExamples

open ParserDifferentialInput ParserDifferentialRuntime ParserDifferentialExamples
open ParserInputInterpretation

abbrev leftReceipt (input : List Cell) := (receipts (known input)).1
abbrev rightReceipt (input : List Cell) := (receipts (known input)).2
abbrev firstSpecification : Specification := ⟨leftKey, left.parser, 7, .first, 10⟩
abbrev lastSpecification : Specification := { firstSpecification with algorithm := .last }
abbrev rightSpecification : Specification := ⟨rightKey, right.parser, 7, .last, 10⟩

theorem independent_specification_identifies_wrong_meaning :
    MisinterpretationOfInput (model (leftReceipt conflicting) lastSpecification) () :=
  (misinterpretation_iff _ _).mpr (by decide)

theorem parser_differential_does_not_identify_which_parser_is_wrong :
    InsufficientlyControlledParserDifferential
      (ParserDifferentialInterpretation.model (known conflicting) (observation conflicting false true none)) () ∧
    ¬ MisinterpretationOfInput (model (leftReceipt conflicting) firstSpecification) () ∧
    ¬ MisinterpretationOfInput (model (rightReceipt conflicting) rightSpecification) () :=
  ⟨actual_security_difference_is_1471, matching_interpretation_excludes_115 _ _ rfl,
    matching_interpretation_excludes_115 _ _ rfl⟩

theorem containment_does_not_erase_a_misinterpreted_input :
    (evaluate .checked environment (some conflicting) machine request).2 =
      .completed (known conflicting) (observation conflicting false false (some .securityDisagreement)) ∧
    MisinterpretationOfInput (model (leftReceipt conflicting) lastSpecification) () ∧
    ¬ InterpretationConflict
      (ParserInteractionInterpretation.model (known conflicting)
        (observation conflicting false false (some .securityDisagreement)) ParserInteractionExamples.approved) () :=
  ⟨rfl, independent_specification_identifies_wrong_meaning,
    ParserInteractionExamples.checked_retains_1471_but_excludes_436.2⟩

theorem harmless_order_difference_is_allowed :
    parse .first normal ≠ parse .last normal ∧
    ¬ MisinterpretationOfInput (model (leftReceipt normal) lastSpecification) () :=
  ⟨by decide, matching_interpretation_excludes_115 _ _ (by decide)⟩

theorem unrelated_field_difference_is_allowed :
    ¬ MisinterpretationOfInput
      (model (leftReceipt [(20, 7), (10, 1), (20, 0)]) lastSpecification) () :=
  matching_interpretation_excludes_115 _ _ (by decide)

theorem actual_rejection_can_be_an_unintended_interpretation :
    MisinterpretationOfInput
      (model ⟨leftKey, left.parser, 7, conflicting, parse .strict conflicting⟩ firstSpecification) () :=
  (misinterpretation_iff _ _).mpr (by decide)

theorem accepting_input_can_violate_a_rejection_specification :
    MisinterpretationOfInput
      (model (leftReceipt conflicting) { firstSpecification with algorithm := .strict }) () :=
  (misinterpretation_iff _ _).mpr (by decide)

theorem missing_field_and_rejected_input_are_distinct :
    project 10 (parse .first [(20, 1), (20, 2)]) = .accepted none ∧
    project 10 (parse .strict [(20, 1), (20, 2)]) = .rejected ∧
    MisinterpretationOfInput
      (model (leftReceipt [(20, 1), (20, 2)]) { firstSpecification with algorithm := .strict }) () :=
  ⟨rfl, rfl, (misinterpretation_iff _ _).mpr (by decide)⟩

theorem empty_known_input_has_a_real_intended_meaning :
    ¬ MisinterpretationOfInput (model (leftReceipt []) lastSpecification) () :=
  matching_interpretation_excludes_115 _ _ rfl

theorem other_component_policy_cannot_be_borrowed :
    ¬ MisinterpretationOfInput (model (leftReceipt conflicting) rightSpecification) () :=
  unbound_specification_excludes_attribution _ _ (by decide)

theorem other_snapshot_policy_cannot_be_borrowed :
    ¬ MisinterpretationOfInput
      (model (leftReceipt conflicting) { lastSpecification with component := (9, 1, 2) }) () :=
  unbound_specification_excludes_attribution _ _ (by decide)

theorem other_incarnation_policy_cannot_be_borrowed :
    ¬ MisinterpretationOfInput
      (model (leftReceipt conflicting) { lastSpecification with component := (10, 1, 3) }) () :=
  unbound_specification_excludes_attribution _ _ (by decide)

theorem other_parser_revision_policy_cannot_be_borrowed :
    ¬ MisinterpretationOfInput
      (model (leftReceipt conflicting) { lastSpecification with parser := (31, 3) }) () :=
  unbound_specification_excludes_attribution _ _ (by decide)

theorem other_format_policy_cannot_be_borrowed :
    ¬ MisinterpretationOfInput
      (model (leftReceipt conflicting) { lastSpecification with format := 8 }) () :=
  unbound_specification_excludes_attribution _ _ (by decide)

/-- Both meanings are independently accepted. A difference alone cannot choose
one as incorrect, even when that difference would otherwise be relevant. -/
def multipleMeanings : InputInterpretation Unit Unit Unit Bool where
  inScope _ := True
  interprets _ _ _ actual := actual = true
  intended _ _ _ _ := True
  securityDifference _ _ _ a b := a ≠ b

theorem two_accepted_meanings_do_not_establish_misinterpretation :
    ¬ MisinterpretationOfInput multipleMeanings () :=
  intended_interpretations_exclude_115 (fun _ _ _ _ => True.intro)

def irrelevantError : InputInterpretation Unit Unit Unit Nat where
  inScope _ := True
  interprets _ _ _ actual := actual = 7
  intended _ _ _ expected := expected = 8
  securityDifference _ _ _ _ _ := False

theorem ordinary_error_without_security_relevance_is_excluded :
    ¬ MisinterpretationOfInput irrelevantError () :=
  security_equivalent_interpretations_exclude_115 (fun _ _ _ _ _ _ => id)

theorem no_intended_meaning_is_not_evidence_of_misinterpretation :
    ¬ MisinterpretationOfInput
      { multipleMeanings with intended := fun _ _ _ _ => False } () := by
  rintro ⟨_, _, _, _, _, _, impossible, _⟩
  exact impossible

theorem an_uninterpreted_input_has_no_actual_witness :
    ¬ MisinterpretationOfInput
      { model (leftReceipt conflicting) lastSpecification with interprets := fun _ _ _ _ => False } () := by
  rintro ⟨_, _, _, _, _, impossible, _⟩
  exact impossible

abbrev audits : List (AuditedEvaluation.Audit (Except ParserInputAssessment.Failure Bool)) :=
  [⟨8, .error .unknownSpecification⟩]

theorem actual_assessment_is_audited :
    ParserInputAssessment.execute 55 (some lastSpecification)
      (evaluate .unchecked environment (some conflicting) machine request).2 audits =
      (.ok true, audits ++ [⟨55, .ok true⟩]) := rfl

theorem matching_assessment_is_audited :
    ParserInputAssessment.execute 55 (some lastSpecification)
      (evaluate .checked environment (some normal) machine request).2 audits =
      (.ok false, audits ++ [⟨55, .ok false⟩]) := rfl

theorem unknown_specification_is_not_a_safe_assessment :
    ParserInputAssessment.execute 55 none
      (evaluate .unchecked environment (some conflicting) machine request).2 audits =
      (.error .unknownSpecification, audits ++ [⟨55, .error .unknownSpecification⟩]) := rfl

theorem unavailable_input_retains_original_failure :
    ParserInputAssessment.execute 55 (some lastSpecification)
      (evaluate .unchecked environment none machine request).2 audits =
      (.error (.sourceUnavailable .unknownInput), audits ++ [⟨55, .error (.sourceUnavailable .unknownInput)⟩]) := rfl

theorem absent_parse_retains_abort_reason :
    ParserInputAssessment.execute 55 (some lastSpecification)
      (evaluate .abortBefore environment (some conflicting) machine request).2 audits =
      (.error (.noParse (some .abortedBeforeParsing)),
       audits ++ [⟨55, .error (.noParse (some .abortedBeforeParsing))⟩]) := rfl

theorem forged_parse_receipts_are_rejected :
    ParserInputAssessment.execute 55 (some lastSpecification)
      (.completed (known conflicting) (observation normal true true none)) audits =
      (.error .invalidReceipts, audits ++ [⟨55, .error .invalidReceipts⟩]) := rfl

theorem ambiguous_equal_component_keys_are_rejected :
    ParserInputAssessment.assess (some lastSpecification)
      (.completed ParserInteractionExamples.sameEntity
        ⟨some (receipts ParserInteractionExamples.sameEntity), false, true, none⟩) =
      .error .ambiguousComponent := rfl

theorem missing_component_is_not_substituted :
    ParserInputAssessment.assess (some { lastSpecification with component := (10, 3, 2) })
      (evaluate .unchecked environment (some conflicting) machine request).2 =
      .error .missingComponent := rfl

theorem wrong_parser_revision_is_rejected :
    ParserInputAssessment.assess (some { lastSpecification with parser := (31, 3) })
      (evaluate .unchecked environment (some conflicting) machine request).2 =
      .error .unboundSpecification := rfl

theorem wrong_format_is_rejected :
    ParserInputAssessment.assess (some { lastSpecification with format := 8 })
      (evaluate .unchecked environment (some conflicting) machine request).2 =
      .error .unboundSpecification := rfl

theorem right_component_uses_its_own_specification :
    ParserInputAssessment.assess (some rightSpecification)
      (evaluate .unchecked environment (some conflicting) machine request).2 = .ok false := rfl

theorem contained_input_is_still_misinterpreted :
    ParserInputAssessment.assess (some lastSpecification)
      (evaluate .checked environment (some conflicting) machine request).2 = .ok true := rfl

end CWE.InputMisinterpretationExamples
