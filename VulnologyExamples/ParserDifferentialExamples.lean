import Vulnology.CWE.ParserDifferentialInterpretation

namespace CWE.ParserDifferentialExamples

open ParserDifferentialInput ParserDifferentialRuntime ParserDifferentialInterpretation

abbrev leftKey : Key := (10, 1, 2)
abbrev rightKey : Key := (10, 2, 2)
abbrev left : Descriptor := ⟨(31, 2), 7, .first⟩
abbrev right : Descriptor := ⟨(32, 2), 7, .last⟩
abbrev request : Request := ⟨55, 10, 1, 2, 2⟩
abbrev environment : Environment := ⟨some [(leftKey, some left), (rightKey, some right)], some [((10, 7), some 10)]⟩
abbrev normal : List Cell := [(10, 1), (20, 5)]
abbrev conflicting : List Cell := [(10, 1), (20, 5), (10, 0)]
abbrev known (input : List Cell) : Known := ⟨leftKey, rightKey, left, right, 10, input⟩
abbrev strictKnown : Known :=
  { known conflicting with left := { left with algorithm := .strict }, right := { right with algorithm := .strict } }
abbrev oldReceipt : Receipt := ⟨(9, 5, 1), (8, 1), 7, [(10, 3)], .fields [(10, 3)]⟩
abbrev machine : Machine := ⟨[oldReceipt], [(oldReceipt, oldReceipt)]⟩
abbrev observation (input : List Cell) (report dispatched : Bool) (failure : Option Failure) : Observation :=
  ⟨some (receipts (known input)), report, dispatched, failure⟩

theorem actual_algorithms_parse_the_same_input :
    parse .first conflicting = .fields [(10, 1), (20, 5)] ∧
    parse .last conflicting = .fields [(10, 0), (20, 5)] ∧
    parse .strict conflicting = .rejected 10 := ⟨rfl, rfl, rfl⟩

theorem known_input_retains_order_and_duplicates :
    admit environment (some conflicting) request = .ok (known conflicting) := rfl

theorem different_inputs_do_not_establish_a_parser_differential :
    ¬ InsufficientlyControlledParserDifferential
      (model (known conflicting)
        ⟨some (⟨leftKey, left.parser, 7, [(10, 1)], .fields [(10, 1)]⟩,
          ⟨rightKey, right.parser, 7, [(10, 0)], .fields [(10, 0)]⟩), false, true, none⟩) () := by
  apply same_input_agreement_excludes_witness
  intro impossible
  cases impossible

theorem actual_security_difference_is_1471 :
    InsufficientlyControlledParserDifferential (model (known conflicting) (observation conflicting false true none)) () :=
  receipt_difference_establishes_1471 _ _ _ _ (by decide) (by decide) rfl (by decide)

theorem unchecked_parses_and_dispatches_real_results :
    evaluate .unchecked environment (some conflicting) machine request =
      (⟨machine.parses ++ [(receipts (known conflicting)).1, (receipts (known conflicting)).2],
        machine.dispatches ++ [receipts (known conflicting)]⟩,
       .completed (known conflicting) (observation conflicting false true none)) := rfl

theorem checked_contains_dispatch_without_erasing_difference :
    evaluate .checked environment (some conflicting) machine request =
      ({ machine with parses := machine.parses ++ [(receipts (known conflicting)).1, (receipts (known conflicting)).2] },
       .completed (known conflicting) (observation conflicting false false (some .securityDisagreement))) ∧
    InsufficientlyControlledParserDifferential
      (model (known conflicting) (observation conflicting false false (some .securityDisagreement))) () :=
  ⟨rfl, receipt_difference_establishes_1471 _ _ _ _ (by decide) (by decide) rfl (by decide)⟩

theorem reporting_agreement_cannot_change_interpretations :
    evaluate .reportAgreement environment (some conflicting) machine request =
      (⟨machine.parses ++ [(receipts (known conflicting)).1, (receipts (known conflicting)).2],
        machine.dispatches ++ [receipts (known conflicting)]⟩,
       .completed (known conflicting) (observation conflicting true true none)) ∧
    InsufficientlyControlledParserDifferential (model (known conflicting) (observation conflicting true true none)) () :=
  ⟨rfl, receipt_difference_establishes_1471 _ _ _ _ (by decide) (by decide) rfl (by decide)⟩

theorem downstream_failure_retains_interpretations_dispatch_and_history (history) :
    execute .abortAfter environment (some conflicting) machine request history =
      ((⟨machine.parses ++ [(receipts (known conflicting)).1, (receipts (known conflicting)).2],
          machine.dispatches ++ [receipts (known conflicting)]⟩,
        .completed (known conflicting) (observation conflicting false true (some .downstreamFailed))),
       history ++ [⟨55, .completed true false true (some .downstreamFailed)⟩]) ∧
    InsufficientlyControlledParserDifferential
      (model (known conflicting) (observation conflicting false true (some .downstreamFailed))) () :=
  ⟨rfl, receipt_difference_establishes_1471 _ _ _ _ (by decide) (by decide) rfl (by decide)⟩

theorem ordinary_order_difference_is_not_security_difference :
    parse .first normal ≠ parse .last normal ∧
    ¬ InsufficientlyControlledParserDifferential (model (known normal) (observation normal true true none)) () :=
  ⟨by decide, receipt_agreement_excludes_witness _ _ _ _ (by decide)⟩

theorem unrelated_field_difference_is_not_security_difference :
    ¬ InsufficientlyControlledParserDifferential
      (model (known [(20, 7), (10, 1), (20, 0)]) (observation [(20, 7), (10, 1), (20, 0)] true true none)) () :=
  receipt_agreement_excludes_witness _ _ _ _ (by decide)

theorem equal_duplicates_can_have_equal_interpretations :
    ¬ InsufficientlyControlledParserDifferential
      (model (known [(10, 1), (10, 1)]) (observation [(10, 1), (10, 1)] true true none)) () :=
  receipt_agreement_excludes_witness _ _ _ _ (by decide)

theorem strict_rejection_differs_from_acceptance :
    InsufficientlyControlledParserDifferential
      (model { known conflicting with right := { right with algorithm := .strict } }
        ⟨some (receipts { known conflicting with right := { right with algorithm := .strict } }), false, false,
          some .securityDisagreement⟩) () :=
  receipt_difference_establishes_1471 _ _ _ _ (by decide) (by decide) rfl (by decide)

theorem two_rejections_do_not_dispatch_or_invent_difference :
    runPair .checked strictKnown machine =
      ({ machine with parses := machine.parses ++ [(receipts strictKnown).1, (receipts strictKnown).2] },
       .completed strictKnown ⟨some (receipts strictKnown), true, false, some .rejectedInput⟩) ∧
    ¬ InsufficientlyControlledParserDifferential
      (model strictKnown ⟨some (receipts strictKnown), true, false, some .rejectedInput⟩) () :=
  ⟨rfl, receipt_agreement_excludes_witness _ _ _ _ rfl⟩

theorem valid_request_is_available :
    evaluate .checked environment (some normal) machine request =
      (⟨machine.parses ++ [(receipts (known normal)).1, (receipts (known normal)).2],
        machine.dispatches ++ [receipts (known normal)]⟩,
       .completed (known normal) (observation normal true true none)) := rfl

theorem known_empty_input_is_parsed_and_dispatched :
    evaluate .checked environment (some []) machine request =
      (⟨machine.parses ++ [(receipts (known [])).1, (receipts (known [])).2],
        machine.dispatches ++ [receipts (known [])]⟩,
       .completed (known []) (observation [] true true none)) := rfl

theorem missing_field_is_an_accepted_interpretation_not_unknown_evidence :
    project 10 (parse .first [(20, 5)]) = .accepted none ∧
    project 10 (parse .strict [(20, 5), (20, 6)]) = .rejected := ⟨rfl, rfl⟩

theorem pre_parse_abort_has_no_local_witness :
    evaluate .abortBefore environment (some conflicting) machine request =
      (machine, .completed (known conflicting) ⟨none, false, false, some .abortedBeforeParsing⟩) ∧
    ¬ InsufficientlyControlledParserDifferential
      (model (known conflicting) ⟨none, false, false, some .abortedBeforeParsing⟩) () :=
  ⟨rfl, no_receipts_excludes_witness _ _ _ _⟩

theorem deny_all_cannot_preserve_availability :
    (evaluate .abortBefore environment (some normal) machine request).1.dispatches ≠
      (evaluate .checked environment (some normal) machine request).1.dispatches := by decide

theorem unknown_parsers_are_retained (history) :
    execute .checked { environment with parsers := none } (some normal) machine request history =
      ((machine, .unavailable .unknownParsers request), history ++ [⟨55, .unavailable .unknownParsers⟩]) := rfl

theorem missing_component_is_retained (history) :
    execute .checked { environment with parsers := some [(leftKey, some left)] } (some normal) machine request history =
      ((machine, .unavailable (.missingParser 2) request), history ++ [⟨55, .unavailable (.missingParser 2)⟩]) := rfl

theorem duplicate_equal_parser_bindings_are_ambiguous (history) :
    execute .checked { environment with parsers := some [(leftKey, some left), (leftKey, some left), (rightKey, some right)] }
      (some normal) machine request history =
      ((machine, .unavailable (.ambiguousParser 1) request), history ++ [⟨55, .unavailable (.ambiguousParser 1)⟩]) := rfl

theorem unknown_parser_is_not_a_default_algorithm (history) :
    execute .checked { environment with parsers := some [(leftKey, none), (rightKey, some right)] }
      (some normal) machine request history =
      ((machine, .unavailable (.unknownParser 1) request), history ++ [⟨55, .unavailable (.unknownParser 1)⟩]) := rfl

theorem other_snapshot_is_not_substituted :
    admit environment (some normal) { request with snapshot := 9 } = .error (.missingParser 1) := rfl

theorem other_incarnation_is_not_substituted :
    admit environment (some normal) { request with incarnation := 1 } = .error (.missingParser 1) := rfl

theorem same_component_is_outside_pair_scope :
    admit environment (some normal) { request with right := 1 } = .error .sameComponent := rfl

theorem same_parser_is_outside_pair_scope :
    admit { environment with parsers := some [(leftKey, some left), (rightKey, some { right with parser := left.parser })] }
      (some normal) request = .error .sameParser := rfl

theorem different_formats_are_not_a_shared_format :
    admit { environment with parsers := some [(leftKey, some left), (rightKey, some { right with format := 8 })] }
      (some normal) request = .error .differentFormats := rfl

theorem unknown_projections_are_retained (history) :
    execute .checked { environment with projections := none } (some normal) machine request history =
      ((machine, .unavailable .unknownProjections request), history ++ [⟨55, .unavailable .unknownProjections⟩]) := rfl

theorem missing_projection_is_retained :
    admit { environment with projections := some [] } (some normal) request = .error .missingProjection := rfl

theorem other_format_projection_is_not_substituted :
    admit { environment with projections := some [((10, 8), some 10)] } (some normal) request = .error .missingProjection := rfl

theorem other_snapshot_projection_is_not_substituted :
    admit { environment with projections := some [((9, 7), some 10)] } (some normal) request = .error .missingProjection := rfl

theorem duplicate_equal_projections_are_ambiguous :
    admit { environment with projections := some [((10, 7), some 10), ((10, 7), some 10)] }
      (some normal) request = .error .ambiguousProjection := rfl

theorem unknown_projection_is_retained (history) :
    execute .checked { environment with projections := some [((10, 7), none)] } (some normal) machine request history =
      ((machine, .unavailable .unknownProjection request), history ++ [⟨55, .unavailable .unknownProjection⟩]) := rfl

theorem unknown_input_is_not_empty (history) :
    execute .checked environment none machine request history =
      ((machine, .unavailable .unknownInput request), history ++ [⟨55, .unavailable .unknownInput⟩]) := rfl

end CWE.ParserDifferentialExamples
