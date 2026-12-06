import Vulnology.CWE.PublishedSpecificationSource
import VulnologyExamples.ExpectedBehaviorExamples

namespace CWE.PublishedSpecificationExamples

open PublishedSpecification.Source
open ExpectedBehaviorExamples (input report specification)

set_option maxRecDepth 4096

abbrev assertion (value : String) := "# witness specification publication/1\nlanguage: typescript\n" ++
  "source-sha256: example\ncallable: label\npublished: " ++ value ++ "\n"
abbrev receipt (value : String) : PublicationReceipt := ⟨specification "green", assertion value⟩
abbrev history : List (AuditedEvaluation.Audit (Except Failure Bool)) := [⟨3, .error .unknownPublication⟩]
abbrev evidence : Evidence := ⟨⟨"label", "green", "blue"⟩, specification "green", true⟩

theorem published_deviation_establishes_684 :
    IncorrectProvisionOfSpecifiedFunctionality evidence.model () := by
  rw [evidence_violation_iff, ExpectedBehavior.Source.evidence_violation_iff]
  decide

theorem known_unpublished_deviation_can_still_be_440 :
    ExpectedBehaviorViolation evidence.behavior.model () ∧
      ¬ IncorrectProvisionOfSpecifiedFunctionality { evidence with published := false }.model () := by
  constructor
  · rw [ExpectedBehavior.Source.evidence_violation_iff]
    decide
  · rw [evidence_violation_iff]
    simp

theorem another_published_specification_cannot_be_borrowed :
    ¬ IncorrectProvisionOfSpecifiedFunctionality
      { evidence.model with published := fun _ document => document = "other" } () := by
  rintro ⟨document, published, ⟨_, bound⟩, _⟩
  have distinct : ("other" : String) ≠ specification "green" := by decide
  exact distinct (published.symm.trans bound)

def otherContext : SpecifiedBehavior.PublishedModel Nat Unit Unit Nat Unit where
  behavior _ := {
    inScope context := context = 7
    specified _ _ _ := True
    performs _ _ _ actual := actual = 1
    conforms _ _ _ actual := actual = 2 }
  published context _ := context = 8

theorem publication_in_another_context_cannot_be_borrowed :
    ¬ IncorrectProvisionOfSpecifiedFunctionality otherContext 7 := by
  apply SpecifiedBehavior.unpublished_specifications_exclude_attribution
  intro _
  change ¬ (7 : Nat) = 8
  decide

theorem publication_does_not_make_an_allowed_result_wrong :
    ¬ IncorrectProvisionOfSpecifiedFunctionality
      ({ behavior := fun _ => ExpectedBehaviorExamples.alternatives, published := fun _ _ => True } :
        SpecifiedBehavior.PublishedModel Unit Unit Unit Nat Unit) () := by
  apply SpecifiedBehavior.conforming_published_specifications_exclude_violation
  intro _ _
  exact ExpectedBehaviorExamples.another_acceptable_result_is_not_a_violation

theorem publication_and_source_are_checked_and_audited :
    execute 9 report input (some (receipt "yes")) history =
      (.ok true, history ++ [⟨9, .ok true⟩]) := rfl

theorem known_unpublished_is_a_bound_negative_assessment :
    execute 9 report input (some (receipt "no")) history =
      (.ok false, history ++ [⟨9, .ok false⟩]) := rfl

theorem published_conforming_behavior_is_a_bound_negative_assessment :
    execute 9 report { input with specification := some (specification "blue") }
      (some ⟨specification "blue", assertion "yes"⟩) history =
      (.ok false, history ++ [⟨9, .ok false⟩]) := rfl

theorem publication_does_not_erase_original_source_deviation :
    ExpectedBehavior.Source.assess report input = .ok true ∧
      assess report input (some (receipt "no")) = .ok false := ⟨rfl, rfl⟩

theorem absent_publication_is_not_known_unpublished :
    execute 9 report input none history =
      (.error .unknownPublication, history ++ [⟨9, .error .unknownPublication⟩]) := rfl

theorem explicit_unknown_publication_retains_its_reason :
    execute 9 report input (some (receipt "unknown")) history =
      (.error (.publication .unknownAssertion), history ++ [⟨9, .error (.publication .unknownAssertion)⟩]) := rfl

theorem invalid_publication_assertion_is_not_false :
    execute 9 report input (some (receipt "maybe")) history =
      (.error (.publication .invalidAssertion), history ++ [⟨9, .error (.publication .invalidAssertion)⟩]) := rfl

theorem malformed_publication_document_is_retained :
    execute 9 report input (some ⟨specification "green", ""⟩) history =
      (.error (.publication (.document .invalidDocument)),
       history ++ [⟨9, .error (.publication (.document .invalidDocument))⟩]) := rfl

theorem another_specification_publication_is_rejected :
    execute 9 report input (some ⟨specification "blue", assertion "yes"⟩) history =
      (.error .differentSpecification, history ++ [⟨9, .error .differentSpecification⟩]) := rfl

theorem exact_specification_text_is_required :
    assess report input (some ⟨specification "green" ++ "\n", assertion "yes"⟩) =
      .error .differentSpecification := rfl

theorem another_revision_publication_is_rejected :
    assess report input (some ⟨specification "green",
      "# witness specification publication/1\nlanguage: typescript\nsource-sha256: other\ncallable: label\npublished: yes\n"⟩) =
      .error (.publication (.document .wrongScope)) := rfl

theorem another_callable_publication_is_rejected :
    assess report input (some ⟨specification "green",
      "# witness specification publication/1\nlanguage: typescript\nsource-sha256: example\ncallable: other\npublished: yes\n"⟩) =
      .error (.publication (.document .wrongScope)) := rfl

theorem another_language_publication_is_rejected :
    assess report input (some ⟨specification "green",
      "# witness specification publication/1\nlanguage: go\nsource-sha256: example\ncallable: label\npublished: yes\n"⟩) =
      .error (.publication (.document .wrongScope)) := rfl

theorem unknown_specification_retains_original_source_failure :
    execute 9 report { input with specification := none } (some (receipt "yes")) history =
      (.error (.source .unknownSpecification), history ++ [⟨9, .error (.source .unknownSpecification)⟩]) := rfl

theorem unpublished_does_not_bypass_source_inspection :
    execute 9 { report with declaration := ⟨0, 0⟩ } input (some (receipt "no")) history =
      (.error (.source (.implementation (.invalidDeclarationSpan 0 0))),
       history ++ [⟨9, .error (.source (.implementation (.invalidDeclarationSpan 0 0)))⟩]) := rfl

theorem publication_cannot_repair_wrong_source_revision :
    execute 9 { report with source_sha256 := "other" } input (some (receipt "yes")) history =
      (.error (.source (.implementation (.wrongRevision "other"))),
       history ++ [⟨9, .error (.source (.implementation (.wrongRevision "other")))⟩]) := rfl

theorem successful_inspection_retains_source_specification_and_publication :
    inspect report input (some (receipt "yes")) = .ok evidence := rfl

end CWE.PublishedSpecificationExamples
