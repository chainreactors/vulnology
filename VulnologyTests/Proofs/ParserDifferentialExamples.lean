import VulnologyExamples.ParserDifferentialExamples

namespace VulnologyTests.Proofs.ParserDifferentialExamples

theorem case_1471_actual_algorithms_parse_the_same_input : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
parse .first conflicting = .fields [(10, 1), (20, 5)] ∧
    parse .last conflicting = .fields [(10, 0), (20, 5)] ∧
    parse .strict conflicting = .rejected 10
) :=
CWE.ParserDifferentialExamples.actual_algorithms_parse_the_same_input

theorem case_1471_known_input_retains_order_and_duplicates : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
admit environment (some conflicting) request = .ok (known conflicting)
) :=
CWE.ParserDifferentialExamples.known_input_retains_order_and_duplicates

theorem case_1471_different_inputs_do_not_establish_a_parser_differential : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
¬ InsufficientlyControlledParserDifferential
      (model (known conflicting)
        ⟨some (⟨leftKey, left.parser, 7, [(10, 1)], .fields [(10, 1)]⟩,
          ⟨rightKey, right.parser, 7, [(10, 0)], .fields [(10, 0)]⟩), false, true, none⟩) ()
) :=
CWE.ParserDifferentialExamples.different_inputs_do_not_establish_a_parser_differential

theorem case_1471_actual_security_difference_is_1471 : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
InsufficientlyControlledParserDifferential (model (known conflicting) (observation conflicting false true none)) ()
) :=
CWE.ParserDifferentialExamples.actual_security_difference_is_1471

theorem case_1471_unchecked_parses_and_dispatches_real_results : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
evaluate .unchecked environment (some conflicting) machine request =
      (⟨machine.parses ++ [(receipts (known conflicting)).1, (receipts (known conflicting)).2],
        machine.dispatches ++ [receipts (known conflicting)]⟩,
       .completed (known conflicting) (observation conflicting false true none))
) :=
CWE.ParserDifferentialExamples.unchecked_parses_and_dispatches_real_results

theorem case_1471_checked_contains_dispatch_without_erasing_difference : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
evaluate .checked environment (some conflicting) machine request =
      ({ machine with parses := machine.parses ++ [(receipts (known conflicting)).1, (receipts (known conflicting)).2] },
       .completed (known conflicting) (observation conflicting false false (some .securityDisagreement))) ∧
    InsufficientlyControlledParserDifferential
      (model (known conflicting) (observation conflicting false false (some .securityDisagreement))) ()
) :=
CWE.ParserDifferentialExamples.checked_contains_dispatch_without_erasing_difference

theorem case_1471_reporting_agreement_cannot_change_interpretations : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
evaluate .reportAgreement environment (some conflicting) machine request =
      (⟨machine.parses ++ [(receipts (known conflicting)).1, (receipts (known conflicting)).2],
        machine.dispatches ++ [receipts (known conflicting)]⟩,
       .completed (known conflicting) (observation conflicting true true none)) ∧
    InsufficientlyControlledParserDifferential (model (known conflicting) (observation conflicting true true none)) ()
) :=
CWE.ParserDifferentialExamples.reporting_agreement_cannot_change_interpretations

theorem case_1471_downstream_failure_retains_interpretations_dispatch_and_history : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
∀ history,
execute .abortAfter environment (some conflicting) machine request history =
      ((⟨machine.parses ++ [(receipts (known conflicting)).1, (receipts (known conflicting)).2],
          machine.dispatches ++ [receipts (known conflicting)]⟩,
        .completed (known conflicting) (observation conflicting false true (some .downstreamFailed))),
       history ++ [⟨55, .completed true false true (some .downstreamFailed)⟩]) ∧
    InsufficientlyControlledParserDifferential
      (model (known conflicting) (observation conflicting false true (some .downstreamFailed))) ()
) :=
CWE.ParserDifferentialExamples.downstream_failure_retains_interpretations_dispatch_and_history

theorem case_1471_ordinary_order_difference_is_not_security_difference : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
parse .first normal ≠ parse .last normal ∧
    ¬ InsufficientlyControlledParserDifferential (model (known normal) (observation normal true true none)) ()
) :=
CWE.ParserDifferentialExamples.ordinary_order_difference_is_not_security_difference

theorem case_1471_unrelated_field_difference_is_not_security_difference : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
¬ InsufficientlyControlledParserDifferential
      (model (known [(20, 7), (10, 1), (20, 0)]) (observation [(20, 7), (10, 1), (20, 0)] true true none)) ()
) :=
CWE.ParserDifferentialExamples.unrelated_field_difference_is_not_security_difference

theorem case_1471_equal_duplicates_can_have_equal_interpretations : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
¬ InsufficientlyControlledParserDifferential
      (model (known [(10, 1), (10, 1)]) (observation [(10, 1), (10, 1)] true true none)) ()
) :=
CWE.ParserDifferentialExamples.equal_duplicates_can_have_equal_interpretations

theorem case_1471_strict_rejection_differs_from_acceptance : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
InsufficientlyControlledParserDifferential
      (model { known conflicting with right := { right with algorithm := .strict } }
        ⟨some (receipts { known conflicting with right := { right with algorithm := .strict } }), false, false,
          some .securityDisagreement⟩) ()
) :=
CWE.ParserDifferentialExamples.strict_rejection_differs_from_acceptance

theorem case_1471_two_rejections_do_not_dispatch_or_invent_difference : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
runPair .checked strictKnown machine =
      ({ machine with parses := machine.parses ++ [(receipts strictKnown).1, (receipts strictKnown).2] },
       .completed strictKnown ⟨some (receipts strictKnown), true, false, some .rejectedInput⟩) ∧
    ¬ InsufficientlyControlledParserDifferential
      (model strictKnown ⟨some (receipts strictKnown), true, false, some .rejectedInput⟩) ()
) :=
CWE.ParserDifferentialExamples.two_rejections_do_not_dispatch_or_invent_difference

theorem case_1471_valid_request_is_available : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
evaluate .checked environment (some normal) machine request =
      (⟨machine.parses ++ [(receipts (known normal)).1, (receipts (known normal)).2],
        machine.dispatches ++ [receipts (known normal)]⟩,
       .completed (known normal) (observation normal true true none))
) :=
CWE.ParserDifferentialExamples.valid_request_is_available

theorem case_1471_known_empty_input_is_parsed_and_dispatched : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
evaluate .checked environment (some []) machine request =
      (⟨machine.parses ++ [(receipts (known [])).1, (receipts (known [])).2],
        machine.dispatches ++ [receipts (known [])]⟩,
       .completed (known []) (observation [] true true none))
) :=
CWE.ParserDifferentialExamples.known_empty_input_is_parsed_and_dispatched

theorem case_1471_missing_field_is_an_accepted_interpretation_not_unknown_evidence : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
project 10 (parse .first [(20, 5)]) = .accepted none ∧
    project 10 (parse .strict [(20, 5), (20, 6)]) = .rejected
) :=
CWE.ParserDifferentialExamples.missing_field_is_an_accepted_interpretation_not_unknown_evidence

theorem case_1471_pre_parse_abort_has_no_local_witness : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
evaluate .abortBefore environment (some conflicting) machine request =
      (machine, .completed (known conflicting) ⟨none, false, false, some .abortedBeforeParsing⟩) ∧
    ¬ InsufficientlyControlledParserDifferential
      (model (known conflicting) ⟨none, false, false, some .abortedBeforeParsing⟩) ()
) :=
CWE.ParserDifferentialExamples.pre_parse_abort_has_no_local_witness

theorem case_1471_deny_all_cannot_preserve_availability : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
(evaluate .abortBefore environment (some normal) machine request).1.dispatches ≠
      (evaluate .checked environment (some normal) machine request).1.dispatches
) :=
CWE.ParserDifferentialExamples.deny_all_cannot_preserve_availability

theorem case_1471_unknown_parsers_are_retained : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
∀ history,
execute .checked { environment with parsers := none } (some normal) machine request history =
      ((machine, .unavailable .unknownParsers request), history ++ [⟨55, .unavailable .unknownParsers⟩])
) :=
CWE.ParserDifferentialExamples.unknown_parsers_are_retained

theorem case_1471_missing_component_is_retained : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
∀ history,
execute .checked { environment with parsers := some [(leftKey, some left)] } (some normal) machine request history =
      ((machine, .unavailable (.missingParser 2) request), history ++ [⟨55, .unavailable (.missingParser 2)⟩])
) :=
CWE.ParserDifferentialExamples.missing_component_is_retained

theorem case_1471_duplicate_equal_parser_bindings_are_ambiguous : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
∀ history,
execute .checked { environment with parsers := some [(leftKey, some left), (leftKey, some left), (rightKey, some right)] }
      (some normal) machine request history =
      ((machine, .unavailable (.ambiguousParser 1) request), history ++ [⟨55, .unavailable (.ambiguousParser 1)⟩])
) :=
CWE.ParserDifferentialExamples.duplicate_equal_parser_bindings_are_ambiguous

theorem case_1471_unknown_parser_is_not_a_default_algorithm : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
∀ history,
execute .checked { environment with parsers := some [(leftKey, none), (rightKey, some right)] }
      (some normal) machine request history =
      ((machine, .unavailable (.unknownParser 1) request), history ++ [⟨55, .unavailable (.unknownParser 1)⟩])
) :=
CWE.ParserDifferentialExamples.unknown_parser_is_not_a_default_algorithm

theorem case_1471_other_snapshot_is_not_substituted : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
admit environment (some normal) { request with snapshot := 9 } = .error (.missingParser 1)
) :=
CWE.ParserDifferentialExamples.other_snapshot_is_not_substituted

theorem case_1471_other_incarnation_is_not_substituted : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
admit environment (some normal) { request with incarnation := 1 } = .error (.missingParser 1)
) :=
CWE.ParserDifferentialExamples.other_incarnation_is_not_substituted

theorem case_1471_same_component_is_outside_pair_scope : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
admit environment (some normal) { request with right := 1 } = .error .sameComponent
) :=
CWE.ParserDifferentialExamples.same_component_is_outside_pair_scope

theorem case_1471_same_parser_is_outside_pair_scope : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
admit { environment with parsers := some [(leftKey, some left), (rightKey, some { right with parser := left.parser })] }
      (some normal) request = .error .sameParser
) :=
CWE.ParserDifferentialExamples.same_parser_is_outside_pair_scope

theorem case_1471_different_formats_are_not_a_shared_format : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
admit { environment with parsers := some [(leftKey, some left), (rightKey, some { right with format := 8 })] }
      (some normal) request = .error .differentFormats
) :=
CWE.ParserDifferentialExamples.different_formats_are_not_a_shared_format

theorem case_1471_unknown_projections_are_retained : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
∀ history,
execute .checked { environment with projections := none } (some normal) machine request history =
      ((machine, .unavailable .unknownProjections request), history ++ [⟨55, .unavailable .unknownProjections⟩])
) :=
CWE.ParserDifferentialExamples.unknown_projections_are_retained

theorem case_1471_missing_projection_is_retained : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
admit { environment with projections := some [] } (some normal) request = .error .missingProjection
) :=
CWE.ParserDifferentialExamples.missing_projection_is_retained

theorem case_1471_other_format_projection_is_not_substituted : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
admit { environment with projections := some [((10, 8), some 10)] } (some normal) request = .error .missingProjection
) :=
CWE.ParserDifferentialExamples.other_format_projection_is_not_substituted

theorem case_1471_other_snapshot_projection_is_not_substituted : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
admit { environment with projections := some [((9, 7), some 10)] } (some normal) request = .error .missingProjection
) :=
CWE.ParserDifferentialExamples.other_snapshot_projection_is_not_substituted

theorem case_1471_duplicate_equal_projections_are_ambiguous : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
admit { environment with projections := some [((10, 7), some 10), ((10, 7), some 10)] }
      (some normal) request = .error .ambiguousProjection
) :=
CWE.ParserDifferentialExamples.duplicate_equal_projections_are_ambiguous

theorem case_1471_unknown_projection_is_retained : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
∀ history,
execute .checked { environment with projections := some [((10, 7), none)] } (some normal) machine request history =
      ((machine, .unavailable .unknownProjection request), history ++ [⟨55, .unavailable .unknownProjection⟩])
) :=
CWE.ParserDifferentialExamples.unknown_projection_is_retained

theorem case_1471_unknown_input_is_not_empty : (
open CWE CWE.ParserDifferentialInput CWE.ParserDifferentialRuntime CWE.ParserDifferentialInterpretation CWE.ParserDifferentialExamples in
∀ history,
execute .checked environment none machine request history =
      ((machine, .unavailable .unknownInput request), history ++ [⟨55, .unavailable .unknownInput⟩])
) :=
CWE.ParserDifferentialExamples.unknown_input_is_not_empty

theorem case_1471_checked_all_inputs_contain_difference : (
∀ environment input machine request known observation, (CWE.ParserDifferentialRuntime.evaluate .checked environment input machine request).2 = .completed known observation → observation.dispatched = true → CWE.ParserDifferentialRuntime.project known.field (CWE.ParserDifferentialRuntime.parse known.left.algorithm known.input) = CWE.ParserDifferentialRuntime.project known.field (CWE.ParserDifferentialRuntime.parse known.right.algorithm known.input)
) :=
CWE.ParserDifferentialInterpretation.checked_evaluation_contains_difference

theorem case_1471_checked_all_agreeing_inputs_available : (
∀ environment input machine request known, CWE.ParserDifferentialInput.admit environment input request = .ok known → CWE.ParserDifferentialRuntime.agrees known (CWE.ParserDifferentialRuntime.receipts known) = true → CWE.ParserDifferentialRuntime.accepted (CWE.ParserDifferentialRuntime.receipts known) = true → (CWE.ParserDifferentialRuntime.evaluate .checked environment input machine request).1.dispatches = machine.dispatches ++ [CWE.ParserDifferentialRuntime.receipts known]
) :=
CWE.ParserDifferentialInterpretation.checked_agreement_available

theorem case_1471_equal_algorithms_have_no_local_witness : (
∀ known report dispatched failure, known.left.algorithm = known.right.algorithm → ¬ CWE.InsufficientlyControlledParserDifferential (CWE.ParserDifferentialInterpretation.model known ⟨some (CWE.ParserDifferentialRuntime.receipts known), report, dispatched, failure⟩) ()
) :=
CWE.ParserDifferentialInterpretation.equal_algorithms_exclude_witness

theorem case_1471_actual_same_input_difference_establishes_1471 : (
∀ known report dispatched failure, known.leftKey ≠ known.rightKey → known.left.parser ≠ known.right.parser → known.left.format = known.right.format → CWE.ParserDifferentialRuntime.project known.field (CWE.ParserDifferentialRuntime.parse known.left.algorithm known.input) ≠ CWE.ParserDifferentialRuntime.project known.field (CWE.ParserDifferentialRuntime.parse known.right.algorithm known.input) → CWE.InsufficientlyControlledParserDifferential (CWE.ParserDifferentialInterpretation.model known ⟨some (CWE.ParserDifferentialRuntime.receipts known), report, dispatched, failure⟩) ()
) :=
CWE.ParserDifferentialInterpretation.receipt_difference_establishes_1471

theorem case_1471_all_results_retain_audit_history : (
∀ program environment input machine request history, (CWE.ParserDifferentialRuntime.execute program environment input machine request history).2 = history ++ [⟨request.occurrence, CWE.ParserDifferentialRuntime.summarize (CWE.ParserDifferentialRuntime.evaluate program environment input machine request)⟩]
) :=
CWE.ParserDifferentialInterpretation.all_results_preserve_history

theorem case_1471_admission_errors_retain_evidence : (
∀ program environment input machine request failure history, CWE.ParserDifferentialInput.admit environment input request = .error failure → CWE.ParserDifferentialRuntime.execute program environment input machine request history = ((machine, .unavailable failure request), history ++ [⟨request.occurrence, .unavailable failure⟩])
) :=
CWE.ParserDifferentialInterpretation.admission_error_preserves_evidence

end VulnologyTests.Proofs.ParserDifferentialExamples
