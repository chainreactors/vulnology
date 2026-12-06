import Vulnology.Mod.CharacterSequences

namespace VulnologyTests.Proofs.CharacterSequences

theorem sequence_escape : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [7, 27, 8, 9]
) :=
CWE.CharacterSequenceExamples.escape_changes

theorem sequence_meta : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [7, 37, 1, 8, 0, 9]
) :=
CWE.CharacterSequenceExamples.meta_changes

theorem sequence_control : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [7, 94, 75, 8]
) :=
CWE.CharacterSequenceExamples.control_changes

theorem sequence_control_no_op : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [94, 75]
) :=
CWE.CharacterSequenceExamples.no_op_control_still_changes_interpretation

theorem sequence_malformed : (
open CWE CWE.CharacterSequenceExamples in ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [7, 27]
) :=
CWE.CharacterSequenceExamples.malformed_escape_changes

theorem sequence_decoded_data : (
open CWE CWE.CharacterSequenceExamples in (run (SyntaxToken.raw [7, 27, 8, 9])).outcome = some ⟨[7, 8, 9], [], false⟩
) :=
CWE.CharacterSequenceExamples.escape_decoded_data

theorem sequence_meta_following_parse : (
open CWE CWE.CharacterSequenceExamples in (run (SyntaxToken.raw [7, 37, 1, 8, 0, 9])).outcome = some ⟨[9], [[7, 8]], true⟩
) :=
CWE.CharacterSequenceExamples.meta_changes_following_parse

theorem sequence_control_effect : (
open CWE CWE.CharacterSequenceExamples in (run (SyntaxToken.raw [7, 94, 75, 8])).outcome = some ⟨[8], [], false⟩
) :=
CWE.CharacterSequenceExamples.control_clears_buffer

theorem sequence_quoted_all : (
open CWE CWE.CharacterSequenceExamples in ∀ input, ¬ ImproperCharacterSequenceNeutralization (model SyntaxToken.quoted) input
) :=
CWE.CharacterSequenceExamples.quoted_all_safe

theorem sequence_ordinary_percent : (
open CWE CWE.CharacterSequenceExamples in ¬ ImproperCharacterSequenceNeutralization (model SyntaxToken.raw) [37, 2, 7]
) :=
CWE.CharacterSequenceExamples.ordinary_percent_not_a_sequence

theorem sequence_permitted : (
open CWE CWE.CharacterSequenceExamples in ∀ input, ¬ ImproperCharacterSequenceNeutralization permitted input
) :=
CWE.CharacterSequenceExamples.permitted_operation_not_a_failure

theorem sequence_no_observation : (
open CWE CWE.CharacterSequenceExamples in ∀ input, ¬ ImproperCharacterSequenceNeutralization missingObservation input
) :=
CWE.CharacterSequenceExamples.missing_observation_safe

theorem sequence_other_wire : (
open CWE CWE.CharacterSequenceExamples in ¬ ImproperCharacterSequenceNeutralization otherWire [7, 27, 8, 9]
) :=
CWE.CharacterSequenceExamples.other_wire_not_a_binding

theorem sequence_decoded_not_executed : (
open CWE CWE.CharacterSequenceExamples in (run (SyntaxToken.raw [27, 94, 75, 7])).outcome = some ⟨[94, 75, 7], [], false⟩ ∧ (observe (SyntaxToken.raw [27, 94, 75, 7])).uses = [⟨⟨[27, 94], 0⟩, .escape [94]⟩]
) :=
CWE.CharacterSequenceExamples.decoded_control_is_not_executed

theorem sequence_wrong_effect : (
open CWE CWE.CharacterSequenceExamples in (⟨⟨[27, 8], 1⟩, .escape [9]⟩ : SequenceUse Nat CWE.CharacterSequenceExamples.State) ∉ (observe (SyntaxToken.raw [7, 27, 8, 9])).uses
) :=
CWE.CharacterSequenceExamples.wrong_effect_not_observed

theorem sequence_empty_span : (
open CWE CWE.CharacterSequenceExamples in ¬ (⟨[], 0⟩ : TokenSpan Nat).Valid 4
) :=
CWE.CharacterSequenceExamples.empty_sequence_not_valid

theorem sequence_outside_span : (
open CWE CWE.CharacterSequenceExamples in ¬ (⟨[27, 8], 3⟩ : TokenSpan Nat).Valid 4
) :=
CWE.CharacterSequenceExamples.out_of_range_sequence_not_valid

theorem sequence_lifts_138 : (
open CWE CWE.CharacterSequenceExamples in ImproperSpecialElementNeutralization (elements SyntaxToken.raw) [7, 27, 8, 9]
) :=
CWE.characterSequenceNeutralization_implies_improperSpecialElementNeutralization CWE.CharacterSequenceExamples.escape_changes

theorem case_150_to_138 : (
open CWE in ∀ {Input Wire Meaning Token State : Type} {m : CharacterSequences Input Wire Meaning Token State} {input : Input}, ImproperCharacterSequenceNeutralization m input → ImproperSpecialElementNeutralization m.observed.elements input
) :=
CWE.characterSequenceNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_150 : (
open CWE CWE.CharacterSequenceExamples in ImproperSpecialElementNeutralization permitted.observed.elements [7, 27, 8, 9] ∧ ¬ ImproperCharacterSequenceNeutralization permitted [7, 27, 8, 9]
) :=
by
  have changed := CWE.characterSequenceNeutralization_implies_improperSpecialElementNeutralization CWE.CharacterSequenceExamples.escape_changes
  exact ⟨changed, CWE.CharacterSequenceExamples.permitted_operation_not_a_failure _⟩

end VulnologyTests.Proofs.CharacterSequences
