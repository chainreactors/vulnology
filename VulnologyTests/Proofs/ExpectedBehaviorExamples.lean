import VulnologyExamples.ExpectedBehaviorExamples

namespace VulnologyTests.Proofs.ExpectedBehaviorExamples

theorem case_440_ordinary_deviation_can_violate_specification_without_115 : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ExpectedBehaviorViolation ordinaryDeviation.specifiedBehavior () ∧
      ¬ MisinterpretationOfInput ordinaryDeviation ()
) :=
CWE.ExpectedBehaviorExamples.ordinary_deviation_can_violate_specification_without_115

theorem case_440_another_acceptable_result_is_not_a_violation : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ¬ ExpectedBehaviorViolation alternatives ()
) :=
CWE.ExpectedBehaviorExamples.another_acceptable_result_is_not_a_violation

theorem case_440_absent_specification_is_not_a_forbidden_result_specification : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ¬ ExpectedBehaviorViolation
      { alternatives with specified := fun _ _ _ => False, conforms := fun _ _ _ _ => False } ()
) :=
CWE.ExpectedBehaviorExamples.absent_specification_is_not_a_forbidden_result_specification

theorem case_440_an_explicitly_forbidden_performance_can_violate_specification : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ExpectedBehaviorViolation { alternatives with conforms := fun _ _ _ _ => False } ()
) :=
CWE.ExpectedBehaviorExamples.an_explicitly_forbidden_performance_can_violate_specification

theorem case_440_unobserved_performance_does_not_supply_a_witness : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ¬ ExpectedBehaviorViolation
      ({ alternatives with performs := fun _ _ _ _ => False, conforms := fun _ _ _ _ => False } :
        SpecifiedBehavior.Model Unit Unit Unit Nat) ()
) :=
CWE.ExpectedBehaviorExamples.unobserved_performance_does_not_supply_a_witness

theorem case_440_one_conforming_performance_does_not_prove_all_behavior_conforms : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in nondeterministic.performs () () () 1 ∧ nondeterministic.conforms () () () 1 ∧
      ExpectedBehaviorViolation nondeterministic ()
) :=
CWE.ExpectedBehaviorExamples.one_conforming_performance_does_not_prove_all_behavior_conforms

theorem case_440_another_subject_specification_cannot_be_borrowed : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ¬ ExpectedBehaviorViolation differentSubjects ()
) :=
CWE.ExpectedBehaviorExamples.another_subject_specification_cannot_be_borrowed

theorem case_440_another_scenario_specification_cannot_be_borrowed : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ¬ ExpectedBehaviorViolation differentScenarios ()
) :=
CWE.ExpectedBehaviorExamples.another_scenario_specification_cannot_be_borrowed

theorem case_440_unknown_claim_observation_is_not_a_contradiction : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ¬ ExpectedBehaviorViolation
      (ClaimObservation.specifiedBehavior [⟨"label", (), "blue", (5 : Nat)⟩]
        ⟨"label", fun () => none⟩) ()
) :=
CWE.ExpectedBehaviorExamples.unknown_claim_observation_is_not_a_contradiction

theorem case_440_unrelated_design_does_not_override_approved_specification : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in InconsistencyBetweenImplementationAndDocumentedDesign
      (⟨[⟨"label", (), "green", (5 : Nat)⟩]⟩ : DesignConsistency.Design String Unit String Nat)
      ⟨"label", fun () => some "blue"⟩ ∧
    ¬ ExpectedBehaviorViolation
      (ClaimObservation.specifiedBehavior [⟨"label", (), "blue", (8 : Nat)⟩]
        ⟨"label", fun () => some "blue"⟩) ()
) :=
CWE.ExpectedBehaviorExamples.unrelated_design_does_not_override_approved_specification

theorem case_440_source_deviation_is_audited : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in execute 9 report input history = (.ok true, history ++ [⟨9, .ok true⟩])
) :=
CWE.ExpectedBehaviorExamples.source_deviation_is_audited

theorem case_440_matching_source_is_audited : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in execute 9 report { input with specification := some (specification "blue") } history =
      (.ok false, history ++ [⟨9, .ok false⟩])
) :=
CWE.ExpectedBehaviorExamples.matching_source_is_audited

theorem case_440_successful_inspection_retains_both_values_and_callable : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in inspect report input = .ok ⟨"label", "green", "blue"⟩
) :=
CWE.ExpectedBehaviorExamples.successful_inspection_retains_both_values_and_callable

theorem case_440_unknown_specification_is_not_a_safe_result : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in execute 9 report { input with specification := none } history =
      (.error .unknownSpecification, history ++ [⟨9, .error .unknownSpecification⟩])
) :=
CWE.ExpectedBehaviorExamples.unknown_specification_is_not_a_safe_result

theorem case_440_malformed_specification_is_not_a_default_value : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in execute 9 report { input with specification := some "" } history =
      (.error (.specification (.document .invalidDocument)),
       history ++ [⟨9, .error (.specification (.document .invalidDocument))⟩])
) :=
CWE.ExpectedBehaviorExamples.malformed_specification_is_not_a_default_value

theorem case_440_other_revision_specification_is_rejected : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in assess report { input with toScope := ⟨"typescript", "another", "label"⟩ } =
      .error (.specification (.document .wrongScope))
) :=
CWE.ExpectedBehaviorExamples.other_revision_specification_is_rejected

theorem case_440_other_callable_specification_is_rejected : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in assess report { input with toScope := ⟨"typescript", "example", "other"⟩ } =
      .error (.specification (.document .wrongScope))
) :=
CWE.ExpectedBehaviorExamples.other_callable_specification_is_rejected

theorem case_440_other_source_revision_is_rejected : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in assess { report with source_sha256 := "other" } input =
      .error (.implementation (.wrongRevision "other"))
) :=
CWE.ExpectedBehaviorExamples.other_source_revision_is_rejected

theorem case_440_other_report_callable_is_rejected : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in assess { report with function := "other" } input =
      .error (.implementation (.wrongScope "typescript" "other"))
) :=
CWE.ExpectedBehaviorExamples.other_report_callable_is_rejected

theorem case_440_a_partial_declaration_cannot_supply_behavior : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in assess { report with declaration := ⟨0, 8⟩ } input =
      .error (.implementation (.unsupportedDeclaration 0))
) :=
CWE.ExpectedBehaviorExamples.a_partial_declaration_cannot_supply_behavior

theorem case_440_an_empty_declaration_is_a_retained_error : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in execute 9 { report with declaration := ⟨0, 0⟩ } input history =
      (.error (.implementation (.invalidDeclarationSpan 0 0)),
       history ++ [⟨9, .error (.implementation (.invalidDeclarationSpan 0 0))⟩])
) :=
CWE.ExpectedBehaviorExamples.an_empty_declaration_is_a_retained_error

theorem case_440_return_evidence_characterization : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ (evidence : Evidence), ExpectedBehaviorViolation evidence.model () ↔ evidence.expected ≠ evidence.actual
) :=
CWE.ExpectedBehavior.Source.evidence_violation_iff

theorem case_440_positive_source_assessment_is_exact : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ report input, assess report input = .ok true ↔ ∃ evidence, inspect report input = .ok evidence ∧ ExpectedBehaviorViolation evidence.model ()
) :=
CWE.ExpectedBehavior.Source.positive_assessment_iff

theorem case_440_negative_source_assessment_retains_inspection : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ report input, assess report input = .ok false ↔ ∃ evidence, inspect report input = .ok evidence ∧ ¬ ExpectedBehaviorViolation evidence.model ()
) :=
CWE.ExpectedBehavior.Source.negative_assessment_iff

theorem case_440_inspection_retains_source_and_specification : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ report input evidence, inspect report input = .ok evidence → input.approved = .ok evidence.expected ∧ report.observe input.language input.revision input.callable input.source = .ok evidence.actual ∧ evidence.callable = input.callable
) :=
CWE.ExpectedBehavior.Source.inspection_preserves_specification_and_source

theorem case_440_all_assessments_preserve_history : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ occurrence report input history, (execute occurrence report input history).2 = history ++ [⟨occurrence, assess report input⟩]
) :=
CWE.ExpectedBehavior.Source.all_assessments_preserve_history

theorem case_440_conforming_performances_exclude_violation : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ (m : SpecifiedBehavior.Model Unit Nat Nat Nat), (∀ subject scenario actual, m.specified () subject scenario → m.performs () subject scenario actual → m.conforms () subject scenario actual) → ¬ ExpectedBehaviorViolation m ()
) :=
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in by intro m conforming; exact SpecifiedBehavior.conforming_performances_exclude_violation conforming

theorem case_440_absent_specification_excludes_attribution : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ (m : SpecifiedBehavior.Model Unit Nat Nat Nat), (∀ subject scenario, ¬ m.specified () subject scenario) → ¬ ExpectedBehaviorViolation m ()
) :=
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in by intro m absent; exact SpecifiedBehavior.absent_specifications_exclude_attribution absent

theorem case_440_absent_performance_excludes_attribution : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ (m : SpecifiedBehavior.Model Unit Nat Nat Nat), (∀ subject scenario actual, ¬ m.performs () subject scenario actual) → ¬ ExpectedBehaviorViolation m ()
) :=
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in by intro m absent; exact SpecifiedBehavior.absent_performances_exclude_attribution absent

theorem case_440_approved_claims_characterize_specification_violation : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ (claims : List (ClaimObservation.Claim Nat Nat Nat Nat)) (behavior : ClaimObservation.Behavior Nat Nat Nat), ExpectedBehaviorViolation (ClaimObservation.specifiedBehavior claims behavior) () ↔ ClaimObservation.Contradicted claims behavior
) :=
ClaimObservation.specification_violation_iff_contradicted

theorem case_440_input_misinterpretation_violates_same_meaning_specification : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ (m : InputInterpretation Unit Nat Nat Nat), MisinterpretationOfInput m () → ExpectedBehaviorViolation m.specifiedBehavior ()
) :=
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in by intro m wrong; exact input_misinterpretation_violates_its_meaning_specification wrong

theorem case_440_documented_design_requires_same_approved_specification : (
open CWE CWE.ExpectedBehavior.Source CWE.ExpectedBehaviorExamples in ∀ (design : DesignConsistency.Design Nat Nat Nat Nat) approved behavior, approved = design.claims → (ExpectedBehaviorViolation (ClaimObservation.specifiedBehavior approved behavior) () ↔ InconsistencyBetweenImplementationAndDocumentedDesign design behavior)
) :=
CWE.documented_design_contradiction_under_same_specification

end VulnologyTests.Proofs.ExpectedBehaviorExamples
