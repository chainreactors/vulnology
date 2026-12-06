import Vulnology.Mod.WhitespaceSyntax

namespace VulnologyTests.Proofs.WhitespaceSyntax

theorem whitespace_space : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 32, 8]
) :=
CWE.WhitespaceExamples.space_changes

theorem whitespace_tab : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 9, 8]
) :=
CWE.WhitespaceExamples.tab_changes

theorem whitespace_repeated : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 32, 32, 8]
) :=
CWE.WhitespaceExamples.repeated_whitespace_changes

theorem whitespace_leading : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization (model SyntaxToken.raw) [32, 7]
) :=
CWE.WhitespaceExamples.leading_whitespace_changes

theorem whitespace_trailing : (
open CWE CWE.WhitespaceExamples in ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 32]
) :=
CWE.WhitespaceExamples.trailing_whitespace_changes

theorem whitespace_empty_field : (
open CWE CWE.WhitespaceExamples in (run (SyntaxToken.raw [7, 32, 32, 8])).state = ⟨[[7], []], [8]⟩
) :=
CWE.WhitespaceExamples.repeated_retains_empty_field

theorem whitespace_equivalent_separators : (
open CWE CWE.WhitespaceExamples in (run (SyntaxToken.raw [7, 32, 8])).state = (run (SyntaxToken.raw [7, 9, 8])).state
) :=
CWE.WhitespaceExamples.space_and_tab_same_fields

theorem whitespace_quoted_all : (
open CWE CWE.WhitespaceExamples in ∀ input, ¬ ImproperWhitespaceNeutralization (model SyntaxToken.quoted) input
) :=
CWE.WhitespaceExamples.quoted_all_safe

theorem whitespace_newline_as_data : (
open CWE CWE.WhitespaceExamples in ¬ ImproperWhitespaceNeutralization (model SyntaxToken.raw) [7, 10, 8]
) :=
CWE.WhitespaceExamples.newline_not_whitespace_here

theorem whitespace_wrong_state : (
open CWE CWE.WhitespaceExamples in (⟨⟨[32], 1⟩, ⟨initial, initial⟩⟩ : SyntaxUse Nat (WhitespaceEffect CWE.WhitespaceExamples.State)) ∉ (observe (SyntaxToken.raw [7, 32, 8])).uses
) :=
CWE.WhitespaceExamples.wrong_state_not_observed

theorem whitespace_permitted : (
open CWE CWE.WhitespaceExamples in ∀ input, ¬ ImproperWhitespaceNeutralization permitted input
) :=
CWE.WhitespaceExamples.permitted_whitespace_not_failure

theorem whitespace_no_observation : (
open CWE CWE.WhitespaceExamples in ∀ input, ¬ ImproperWhitespaceNeutralization missingObservation input
) :=
CWE.WhitespaceExamples.missing_observation_safe

theorem whitespace_lifts_138 : (
open CWE CWE.WhitespaceExamples in ImproperSpecialElementNeutralization (elements SyntaxToken.raw) [7, 32, 8]
) :=
CWE.whitespaceNeutralization_implies_improperSpecialElementNeutralization CWE.WhitespaceExamples.space_changes

theorem case_156_to_138 : (
open CWE in ∀ {Input Wire Meaning Token MachineState : Type} {m : WhitespaceSyntax Input Wire Meaning Token MachineState} {input : Input}, ImproperWhitespaceNeutralization m input → ImproperSpecialElementNeutralization m.observed.elements input
) :=
CWE.whitespaceNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_156 : (
open CWE CWE.WhitespaceExamples in ImproperSpecialElementNeutralization permitted.observed.elements [7, 32, 8] ∧ ¬ ImproperWhitespaceNeutralization permitted [7, 32, 8]
) :=
by
  have changed := CWE.whitespaceNeutralization_implies_improperSpecialElementNeutralization CWE.WhitespaceExamples.space_changes
  exact ⟨changed, CWE.WhitespaceExamples.permitted_whitespace_not_failure _⟩

end VulnologyTests.Proofs.WhitespaceSyntax
