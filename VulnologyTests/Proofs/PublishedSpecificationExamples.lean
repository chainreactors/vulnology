import VulnologyExamples.PublishedSpecificationExamples

namespace VulnologyTests.Proofs.PublishedSpecificationExamples

theorem case_684_published_deviation_establishes_684 : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in IncorrectProvisionOfSpecifiedFunctionality evidence.model ()
) :=
CWE.PublishedSpecificationExamples.published_deviation_establishes_684

theorem case_684_known_unpublished_deviation_can_still_be_440 : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ExpectedBehaviorViolation evidence.behavior.model () ∧
      ¬ IncorrectProvisionOfSpecifiedFunctionality { evidence with published := false }.model ()
) :=
CWE.PublishedSpecificationExamples.known_unpublished_deviation_can_still_be_440

theorem case_684_another_published_specification_cannot_be_borrowed : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ¬ IncorrectProvisionOfSpecifiedFunctionality
      { evidence.model with published := fun _ document => document = "other" } ()
) :=
CWE.PublishedSpecificationExamples.another_published_specification_cannot_be_borrowed

theorem case_684_publication_in_another_context_cannot_be_borrowed : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ¬ IncorrectProvisionOfSpecifiedFunctionality otherContext 7
) :=
CWE.PublishedSpecificationExamples.publication_in_another_context_cannot_be_borrowed

theorem case_684_publication_does_not_make_an_allowed_result_wrong : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ¬ IncorrectProvisionOfSpecifiedFunctionality
      ({ behavior := fun _ => ExpectedBehaviorExamples.alternatives, published := fun _ _ => True } :
        SpecifiedBehavior.PublishedModel Unit Unit Unit Nat Unit) ()
) :=
CWE.PublishedSpecificationExamples.publication_does_not_make_an_allowed_result_wrong

theorem case_684_publication_and_source_are_checked_and_audited : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 report input (some (receipt "yes")) history =
      (.ok true, history ++ [⟨9, .ok true⟩])
) :=
CWE.PublishedSpecificationExamples.publication_and_source_are_checked_and_audited

theorem case_684_known_unpublished_is_a_bound_negative_assessment : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 report input (some (receipt "no")) history =
      (.ok false, history ++ [⟨9, .ok false⟩])
) :=
CWE.PublishedSpecificationExamples.known_unpublished_is_a_bound_negative_assessment

theorem case_684_published_conforming_behavior_is_a_bound_negative_assessment : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 report { input with specification := some (specification "blue") }
      (some ⟨specification "blue", assertion "yes"⟩) history =
      (.ok false, history ++ [⟨9, .ok false⟩])
) :=
CWE.PublishedSpecificationExamples.published_conforming_behavior_is_a_bound_negative_assessment

theorem case_684_publication_does_not_erase_original_source_deviation : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ExpectedBehavior.Source.assess report input = .ok true ∧
      assess report input (some (receipt "no")) = .ok false
) :=
CWE.PublishedSpecificationExamples.publication_does_not_erase_original_source_deviation

theorem case_684_absent_publication_is_not_known_unpublished : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 report input none history =
      (.error .unknownPublication, history ++ [⟨9, .error .unknownPublication⟩])
) :=
CWE.PublishedSpecificationExamples.absent_publication_is_not_known_unpublished

theorem case_684_explicit_unknown_publication_retains_its_reason : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 report input (some (receipt "unknown")) history =
      (.error (.publication .unknownAssertion), history ++ [⟨9, .error (.publication .unknownAssertion)⟩])
) :=
CWE.PublishedSpecificationExamples.explicit_unknown_publication_retains_its_reason

theorem case_684_invalid_publication_assertion_is_not_false : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 report input (some (receipt "maybe")) history =
      (.error (.publication .invalidAssertion), history ++ [⟨9, .error (.publication .invalidAssertion)⟩])
) :=
CWE.PublishedSpecificationExamples.invalid_publication_assertion_is_not_false

theorem case_684_malformed_publication_document_is_retained : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 report input (some ⟨specification "green", ""⟩) history =
      (.error (.publication (.document .invalidDocument)),
       history ++ [⟨9, .error (.publication (.document .invalidDocument))⟩])
) :=
CWE.PublishedSpecificationExamples.malformed_publication_document_is_retained

theorem case_684_another_specification_publication_is_rejected : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 report input (some ⟨specification "blue", assertion "yes"⟩) history =
      (.error .differentSpecification, history ++ [⟨9, .error .differentSpecification⟩])
) :=
CWE.PublishedSpecificationExamples.another_specification_publication_is_rejected

theorem case_684_exact_specification_text_is_required : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in assess report input (some ⟨specification "green" ++ "\n", assertion "yes"⟩) =
      .error .differentSpecification
) :=
CWE.PublishedSpecificationExamples.exact_specification_text_is_required

theorem case_684_another_revision_publication_is_rejected : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in assess report input (some ⟨specification "green",
      "# witness specification publication/1\nlanguage: typescript\nsource-sha256: other\ncallable: label\npublished: yes\n"⟩) =
      .error (.publication (.document .wrongScope))
) :=
CWE.PublishedSpecificationExamples.another_revision_publication_is_rejected

theorem case_684_another_callable_publication_is_rejected : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in assess report input (some ⟨specification "green",
      "# witness specification publication/1\nlanguage: typescript\nsource-sha256: example\ncallable: other\npublished: yes\n"⟩) =
      .error (.publication (.document .wrongScope))
) :=
CWE.PublishedSpecificationExamples.another_callable_publication_is_rejected

theorem case_684_another_language_publication_is_rejected : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in assess report input (some ⟨specification "green",
      "# witness specification publication/1\nlanguage: go\nsource-sha256: example\ncallable: label\npublished: yes\n"⟩) =
      .error (.publication (.document .wrongScope))
) :=
CWE.PublishedSpecificationExamples.another_language_publication_is_rejected

theorem case_684_unknown_specification_retains_original_source_failure : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 report { input with specification := none } (some (receipt "yes")) history =
      (.error (.source .unknownSpecification), history ++ [⟨9, .error (.source .unknownSpecification)⟩])
) :=
CWE.PublishedSpecificationExamples.unknown_specification_retains_original_source_failure

theorem case_684_unpublished_does_not_bypass_source_inspection : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 { report with declaration := ⟨0, 0⟩ } input (some (receipt "no")) history =
      (.error (.source (.implementation (.invalidDeclarationSpan 0 0))),
       history ++ [⟨9, .error (.source (.implementation (.invalidDeclarationSpan 0 0)))⟩])
) :=
CWE.PublishedSpecificationExamples.unpublished_does_not_bypass_source_inspection

theorem case_684_publication_cannot_repair_wrong_source_revision : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in execute 9 { report with source_sha256 := "other" } input (some (receipt "yes")) history =
      (.error (.source (.implementation (.wrongRevision "other"))),
       history ++ [⟨9, .error (.source (.implementation (.wrongRevision "other")))⟩])
) :=
CWE.PublishedSpecificationExamples.publication_cannot_repair_wrong_source_revision

theorem case_684_successful_inspection_retains_source_specification_and_publication : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in inspect report input (some (receipt "yes")) = .ok evidence
) :=
CWE.PublishedSpecificationExamples.successful_inspection_retains_source_specification_and_publication

theorem case_684_publication_read_retains_exact_identity : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ∀ receipt scope specification published, PublicationReceipt.read receipt scope specification = .ok published → receipt.specification = specification ∧ SourcePolicy.booleanAssertion scope "# witness specification publication/1" "published" receipt.assertion = .ok published
) :=
CWE.PublishedSpecification.Source.publication_read_preserves_identity

theorem case_684_evidence_characterizes_published_behavior_violation : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ∀ (evidence : Evidence), IncorrectProvisionOfSpecifiedFunctionality evidence.model () ↔ evidence.published = true ∧ ExpectedBehaviorViolation evidence.behavior.model ()
) :=
CWE.PublishedSpecification.Source.evidence_violation_iff

theorem case_684_positive_source_assessment_is_exact : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ∀ report input publication, assess report input publication = .ok true ↔ ∃ evidence, inspect report input publication = .ok evidence ∧ IncorrectProvisionOfSpecifiedFunctionality evidence.model ()
) :=
CWE.PublishedSpecification.Source.positive_assessment_iff

theorem case_684_negative_source_assessment_retains_complete_inspection : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ∀ report input publication, assess report input publication = .ok false ↔ ∃ evidence, inspect report input publication = .ok evidence ∧ ¬ IncorrectProvisionOfSpecifiedFunctionality evidence.model ()
) :=
CWE.PublishedSpecification.Source.negative_assessment_iff

theorem case_684_inspection_retains_source_specification_and_publication : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ∀ report input publication evidence, inspect report input publication = .ok evidence → ExpectedBehavior.Source.inspect report input = .ok evidence.behavior ∧ input.specification = some evidence.specification ∧ ∃ receipt, publication = some receipt ∧ receipt.specification = evidence.specification ∧ SourcePolicy.booleanAssertion input.toScope "# witness specification publication/1" "published" receipt.assertion = .ok evidence.published
) :=
CWE.PublishedSpecification.Source.inspection_preserves_source_and_publication

theorem case_684_all_assessments_preserve_history : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ∀ occurrence report input publication history, (execute occurrence report input publication history).2 = history ++ [⟨occurrence, assess report input publication⟩]
) :=
CWE.PublishedSpecification.Source.all_assessments_preserve_history

theorem case_684_684_requires_same_published_440_witness : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ∀ (m : SpecifiedBehavior.PublishedModel Unit Nat Nat Nat Nat), IncorrectProvisionOfSpecifiedFunctionality m () → ∃ specification, m.published () specification ∧ ExpectedBehaviorViolation (m.behavior specification) ()
) :=
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in by intro m wrong; exact specified_functionality_requires_published_behavior_violation wrong

theorem case_684_440_establishes_684_with_exact_publication : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ∀ (m : SpecifiedBehavior.PublishedModel Unit Nat Nat Nat Nat) specification, m.published () specification → ExpectedBehaviorViolation (m.behavior specification) () → IncorrectProvisionOfSpecifiedFunctionality m ()
) :=
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in by intro m specification published wrong; exact expected_behavior_violation_establishes_684_when_published published wrong

theorem case_684_unpublished_specifications_exclude_attribution : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ∀ (m : SpecifiedBehavior.PublishedModel Unit Nat Nat Nat Nat), (∀ specification, ¬ m.published () specification) → ¬ IncorrectProvisionOfSpecifiedFunctionality m ()
) :=
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in by intro m absent; exact SpecifiedBehavior.unpublished_specifications_exclude_attribution absent

theorem case_684_conforming_published_specifications_exclude_violation : (
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in ∀ (m : SpecifiedBehavior.PublishedModel Unit Nat Nat Nat Nat), (∀ specification, m.published () specification → ¬ ExpectedBehaviorViolation (m.behavior specification) ()) → ¬ IncorrectProvisionOfSpecifiedFunctionality m ()
) :=
open CWE CWE.PublishedSpecification.Source CWE.PublishedSpecificationExamples in open CWE.ExpectedBehaviorExamples (input report specification) in by intro m conforming; exact SpecifiedBehavior.conforming_published_specifications_exclude_violation conforming

end VulnologyTests.Proofs.PublishedSpecificationExamples
