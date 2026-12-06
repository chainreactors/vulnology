import Vulnology.Mod.SpecialElementConsistency

namespace VulnologyTests.Proofs.SpecialElementConsistency

theorem consistency_wrong_order : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [1, 7, 0]
) :=
CWE.SpecialElementConsistencyExamples.wrong_order

theorem consistency_wrong_nesting : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [0, 2, 1, 3]
) :=
CWE.SpecialElementConsistencyExamples.wrong_nesting

theorem consistency_reserved_words : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [12, 13, 7, 10, 11]
) :=
CWE.SpecialElementConsistencyExamples.wrong_reserved_word_order

theorem consistency_quoted_all : (
open CWE CWE.SpecialElementConsistencyExamples in ∀ input, ¬ ImproperInconsistentSpecialElementHandling (model SyntaxToken.quoted) input
) :=
CWE.SpecialElementConsistencyExamples.quoted_all_safe

theorem consistency_correct_nesting : (
open CWE CWE.SpecialElementConsistencyExamples in ¬ ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [0, 2, 7, 3, 1]
) :=
CWE.SpecialElementConsistencyExamples.correctly_nested

theorem consistency_balanced_meaning : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperSpecialElementNeutralization (elements SyntaxToken.raw) [0, 7, 1]
) :=
CWE.SpecialElementConsistencyExamples.balanced_can_still_change_meaning

theorem consistency_single_element : (
open CWE CWE.SpecialElementConsistencyExamples in ¬ ImproperInconsistentSpecialElementHandling (model SyntaxToken.raw) [1]
) :=
CWE.SpecialElementConsistencyExamples.single_element_not_inconsistent

theorem consistency_duplicate_position : (
open CWE CWE.SpecialElementConsistencyExamples in ¬ ([⟨[0], 0⟩, ⟨[1], 0⟩] : List (TokenSpan Nat)).Pairwise (fun left right => left.position < right.position)
) :=
CWE.SpecialElementConsistencyExamples.duplicate_position_not_ordered

theorem consistency_reversed_evidence : (
open CWE CWE.SpecialElementConsistencyExamples in ¬ ([⟨[1], 2⟩, ⟨[0], 0⟩] : List (TokenSpan Nat)).Pairwise (fun left right => left.position < right.position)
) :=
CWE.SpecialElementConsistencyExamples.reversed_evidence_not_ordered

theorem consistency_not_required : (
open CWE CWE.SpecialElementConsistencyExamples in ∀ input, ¬ ImproperInconsistentSpecialElementHandling notRequired input
) :=
CWE.SpecialElementConsistencyExamples.unrequired_agreement_not_failure

theorem consistency_no_observation : (
open CWE CWE.SpecialElementConsistencyExamples in ∀ input, ¬ ImproperInconsistentSpecialElementHandling missingObservation input
) :=
CWE.SpecialElementConsistencyExamples.missing_observation_safe

theorem consistency_lifts_138 : (
open CWE CWE.SpecialElementConsistencyExamples in ImproperSpecialElementNeutralization (elements SyntaxToken.raw) [0, 2, 1, 3]
) :=
CWE.inconsistentSpecialElementHandling_implies_improperSpecialElementNeutralization CWE.SpecialElementConsistencyExamples.wrong_nesting

end VulnologyTests.Proofs.SpecialElementConsistency
