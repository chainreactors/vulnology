import Vulnology.Mod.MatchingSymbols

namespace VulnologyTests.Proofs.MatchingSymbols

theorem matching_star : (
open CWE CWE.MatchingSymbolExamples in ImproperMatchingSymbolNeutralization (model domain SyntaxToken.raw) [7, 42]
) :=
CWE.MatchingSymbolExamples.star_changes

theorem matching_question : (
open CWE CWE.MatchingSymbolExamples in ImproperMatchingSymbolNeutralization (model domain SyntaxToken.raw) [7, 63]
) :=
CWE.MatchingSymbolExamples.question_changes

theorem matching_star_selection : (
open CWE CWE.MatchingSymbolExamples in select domain (SyntaxToken.raw [7, 42]) = [[7], [7, 8], [7, 8, 9]]
) :=
CWE.MatchingSymbolExamples.star_matches_zero_or_more

theorem matching_question_selection : (
open CWE CWE.MatchingSymbolExamples in select domain (SyntaxToken.raw [7, 63]) = [[7, 8]]
) :=
CWE.MatchingSymbolExamples.question_matches_exactly_one

theorem matching_quoted_marker : (
open CWE CWE.MatchingSymbolExamples in select domain (SyntaxToken.quoted [42]) = [[42]]
) :=
CWE.MatchingSymbolExamples.quoted_marker_matches_itself

theorem matching_quoted_all : (
open CWE CWE.MatchingSymbolExamples in ∀ domain input, ¬ ImproperMatchingSymbolNeutralization (model domain SyntaxToken.quoted) input
) :=
CWE.MatchingSymbolExamples.quoted_all_safe

theorem matching_no_results : (
open CWE CWE.MatchingSymbolExamples in ¬ ImproperMatchingSymbolNeutralization (model domain SyntaxToken.raw) [99, 42]
) :=
CWE.MatchingSymbolExamples.no_selected_candidates_not_failure

theorem matching_same_results : (
open CWE CWE.MatchingSymbolExamples in ¬ ImproperMatchingSymbolNeutralization (model [[42]] SyntaxToken.raw) [42]
) :=
CWE.MatchingSymbolExamples.same_selection_not_failure

theorem matching_wrong_results : (
open CWE CWE.MatchingSymbolExamples in (⟨⟨[42], 1⟩, ⟨domain, [[42]]⟩⟩ : SyntaxUse Nat (MatchEffect (List Nat))) ∉ (observe domain (SyntaxToken.raw [7, 42])).uses
) :=
CWE.MatchingSymbolExamples.wrong_selection_not_observed

theorem matching_permitted : (
open CWE CWE.MatchingSymbolExamples in ∀ input, ¬ ImproperMatchingSymbolNeutralization permitted input
) :=
CWE.MatchingSymbolExamples.permitted_matching_not_failure

theorem matching_lifts_138 : (
open CWE CWE.MatchingSymbolExamples in ImproperSpecialElementNeutralization (elements domain SyntaxToken.raw) [7, 42]
) :=
CWE.matchingSymbolNeutralization_implies_improperSpecialElementNeutralization CWE.MatchingSymbolExamples.star_changes

theorem case_155_to_138 : (
open CWE in ∀ {Input Wire Meaning Token Candidate : Type} {m : MatchingSymbols Input Wire Meaning Token Candidate} {input : Input}, ImproperMatchingSymbolNeutralization m input → ImproperSpecialElementNeutralization m.observed.elements input
) :=
CWE.matchingSymbolNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_155 : (
open CWE CWE.MatchingSymbolExamples in ImproperSpecialElementNeutralization permitted.observed.elements [7, 42] ∧ ¬ ImproperMatchingSymbolNeutralization permitted [7, 42]
) :=
by
  have changed := CWE.matchingSymbolNeutralization_implies_improperSpecialElementNeutralization CWE.MatchingSymbolExamples.star_changes
  exact ⟨changed, CWE.MatchingSymbolExamples.permitted_matching_not_failure _⟩

end VulnologyTests.Proofs.MatchingSymbols
