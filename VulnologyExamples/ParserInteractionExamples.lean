import Vulnology.CWE.ParserInteractionInterpretation
import VulnologyExamples.ParserDifferentialExamples

namespace CWE.ParserInteractionExamples

open ParserDifferentialInput ParserDifferentialRuntime ParserDifferentialExamples
open ParserInteractionRuntime ParserInteractionInterpretation

abbrev approved : Contracts := ⟨.first, .last⟩
abbrev incorrectSpecification : Contracts := ⟨.strict, .last⟩
abbrev sameEntity : Known := { known conflicting with rightKey := leftKey }
abbrev initial : ParserInteractionRuntime.State := ⟨machine, [⟨7, known normal, .accepted (some 1)⟩],
  [⟨7, .unavailable .unknownInput⟩]⟩

theorem unchecked_difference_causes_wrong_peer_expectation :
    (ParserInteractionRuntime.execute .unchecked environment (some conflicting) initial request).1.actions =
      initial.actions ++ [⟨55, known conflicting, .accepted (some 1)⟩] ∧
    rightView (known conflicting) = .accepted (some 0) ∧
    InterpretationConflict (model (known conflicting) (observation conflicting false true none) approved) () :=
  ⟨rfl, rfl, (conflict_iff _ _ _).mpr (by decide)⟩

theorem independent_conformance_establishes_435 :
    ImproperInteraction
      (model (known conflicting) (observation conflicting false true none) approved).toComponentInteraction () :=
  conforming_conflict_establishes_435 _ _ _ (fun _ => rfl) (fun _ => rfl) (by decide)

theorem parser_conformance_is_not_inferred_from_one_input :
    parse .first normal = parse .strict normal ∧ ¬ conforms .first .strict := by
  refine ⟨rfl, ?_⟩
  intro allInputs
  have impossible := allInputs conflicting
  cases impossible

theorem nonconforming_component_does_not_establish_435 :
    ¬ ImproperInteraction
      (model (known conflicting) (observation conflicting false true none) incorrectSpecification).toComponentInteraction () := by
  intro witness
  exact parser_conformance_is_not_inferred_from_one_input.2 ((improper_iff _ _ _).mp witness).2.1

theorem nonconformance_does_not_erase_436 :
    InterpretationConflict
      (model (known conflicting) (observation conflicting false true none) incorrectSpecification) () :=
  (conflict_iff _ _ _).mpr (by decide)

theorem checked_retains_1471_but_excludes_436 :
    InsufficientlyControlledParserDifferential
      (ParserDifferentialInterpretation.model (known conflicting)
        (observation conflicting false false (some .securityDisagreement))) () ∧
    ¬ InterpretationConflict
      (model (known conflicting) (observation conflicting false false (some .securityDisagreement)) approved) () := by
  refine ⟨ParserDifferentialExamples.checked_contains_dispatch_without_erasing_difference.2, ?_⟩
  rw [conflict_iff]
  decide

theorem checked_has_no_incorrect_integrated_action :
    ¬ ImproperInteraction
      (model (known conflicting) (observation conflicting false false (some .securityDisagreement)) approved).toComponentInteraction () := by
  intro witness
  exact checked_retains_1471_but_excludes_436.2 ((conflict_iff _ _ _).mpr ((improper_iff _ _ _).mp witness).1)

theorem containment_preserves_receipts_error_and_history :
    ParserInteractionRuntime.execute .checked environment (some conflicting) initial request =
      (⟨{ machine with parses := machine.parses ++ [(receipts (known conflicting)).1, (receipts (known conflicting)).2] },
        initial.actions, initial.history ++ [⟨55, .completed true false false (some .securityDisagreement)⟩]⟩,
       .completed (known conflicting) (observation conflicting false false (some .securityDisagreement))) := rfl

theorem reported_agreement_cannot_erase_wrong_action :
    InterpretationConflict (model (known conflicting) (observation conflicting true true none) approved) () :=
  (conflict_iff _ _ _).mpr (by decide)

theorem downstream_failure_preserves_performed_action :
    (ParserInteractionRuntime.execute .abortAfter environment (some conflicting) initial request).1.actions =
      initial.actions ++ [⟨55, known conflicting, .accepted (some 1)⟩] ∧
    (ParserInteractionRuntime.execute .abortAfter environment (some conflicting) initial request).1.history =
      initial.history ++ [⟨55, .completed true false true (some .downstreamFailed)⟩] ∧
    InterpretationConflict
      (model (known conflicting) (observation conflicting false true (some .downstreamFailed)) approved) () :=
  ⟨rfl, rfl, (conflict_iff _ _ _).mpr (by decide)⟩

theorem legitimate_agreement_remains_available :
    (ParserInteractionRuntime.execute .checked environment (some normal) initial request).1.actions =
      initial.actions ++ [⟨55, known normal, .accepted (some 1)⟩] ∧
    ¬ InterpretationConflict (model (known normal) (observation normal true true none) approved) () := by
  refine ⟨rfl, ?_⟩
  rw [conflict_iff]
  decide

theorem ordinary_order_difference_is_not_a_wrong_action :
    parse .first normal ≠ parse .last normal ∧
    ¬ InterpretationConflict (model (known normal) (observation normal true true none) approved) () :=
  ⟨by decide, legitimate_agreement_remains_available.2⟩

theorem irrelevant_field_difference_is_excluded :
    ¬ InterpretationConflict
      (model (known [(20, 7), (10, 1), (20, 0)])
        (observation [(20, 7), (10, 1), (20, 0)] true true none) approved) () := by
  rw [conflict_iff]
  decide

theorem missing_field_is_a_real_state :
    (ParserInteractionRuntime.execute .checked environment (some []) initial request).1.actions =
      initial.actions ++ [⟨55, known [], .accepted none⟩] := rfl

theorem unknown_input_retains_error_without_inventing_action :
    ParserInteractionRuntime.execute .unchecked environment none initial request =
      ({ initial with history := initial.history ++ [⟨55, .unavailable .unknownInput⟩] },
       .unavailable .unknownInput request) := rfl

theorem unknown_parser_retains_error_without_inventing_action :
    ParserInteractionRuntime.execute .unchecked { environment with parsers := none } (some conflicting) initial request =
      ({ initial with history := initial.history ++ [⟨55, .unavailable .unknownParsers⟩] },
       .unavailable .unknownParsers request) := rfl

theorem abort_before_parse_has_no_action :
    (ParserInteractionRuntime.execute .abortBefore environment (some conflicting) initial request).1.actions = initial.actions ∧
    ¬ InterpretationConflict
      (model (known conflicting) ⟨none, false, false, some .abortedBeforeParsing⟩ approved) () := by
  refine ⟨rfl, ?_⟩
  rw [conflict_iff]
  decide

theorem forged_receipts_are_outside_the_bound_model :
    ¬ InterpretationConflict
      (model (known conflicting) (observation normal true true none) approved) () := by
  rw [conflict_iff]
  decide

theorem one_entity_does_not_establish_two_product_conflict :
    ¬ InterpretationConflict (model sameEntity ⟨some (receipts sameEntity), false, true, none⟩ approved) () := by
  rw [conflict_iff]
  decide

/-- Integration can fail without any interpretation conflict. This toy
composition models two correct resource producers exceeding a shared limit. -/
def capacityInteraction : InterpretingInteraction Unit Bool Nat Unit Bool where
  inScope _ := True
  integrates _ a b := a = false ∧ b = true
  independentlyCorrect _ _ := True
  produces _ _ _ behavior := behavior = 2
  correct _ _ _ behavior := behavior ≤ 1
  interprets _ _ _ _ := False
  actsOnPerception _ _ _ _ _ _ _ := False

theorem correct_components_can_fail_integration_without_interpretation :
    ImproperInteraction capacityInteraction.toComponentInteraction () ∧
    ¬ InterpretationConflict capacityInteraction () := by
  refine ⟨⟨True.intro, false, true, 2, by decide, ⟨rfl, rfl⟩, True.intro, True.intro, rfl, ?_⟩, ?_⟩
  · change ¬ (2 ≤ 1)
    decide
  · exact no_perception_based_action_excludes_436 (fun _ _ _ _ _ _ => id)

theorem an_unrelated_bad_action_is_not_a_perception_witness :
    ¬ InterpretationConflict
      { model (known conflicting) (observation conflicting false true none) approved with
        actsOnPerception := fun _ _ _ _ _ _ _ => False } () :=
  no_perception_based_action_excludes_436 (fun _ _ _ _ _ _ => id)

end CWE.ParserInteractionExamples
