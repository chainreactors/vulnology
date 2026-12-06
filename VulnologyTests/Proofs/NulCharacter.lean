import Vulnology.CWE.NulCharacter

namespace VulnologyTests.Proofs.NulCharacter

theorem nul_special_element : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in NullCharacterNeutralization (model .raw) [7, 0, 8]
) :=
CWE.NulCharacterExamples.nul_changes

theorem nul_lifts_138 : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in ImproperSpecialElementNeutralization (model .raw).elements [7, 0, 8]
) :=
CWE.nullCharacterNeutralization_implies_improperSpecialElementNeutralization CWE.NulCharacterExamples.nul_changes

theorem nul_retains_suffix : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in CWE.NeutralizationExamples.parse (CWE.NeutralizationExamples.raw [7, 0, 8]) = [[7], [8]]
) :=
CWE.NulCharacterExamples.nul_retains_suffix

theorem nul_quoted_all : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in ∀ input, ¬ NullCharacterNeutralization (model .quoted) input
) :=
CWE.NulCharacterExamples.quoted_all_safe

theorem nul_can_be_literal : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in 0 ∈ (model .quoted).source [7, 0, 8] ∧ ¬ NullCharacterNeutralization (model .quoted) [7, 0, 8]
) :=
CWE.NulCharacterExamples.nul_can_be_literal

theorem nul_absent_safe : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in ¬ NullCharacterNeutralization (model .raw) [7, 8]
) :=
CWE.NulCharacterExamples.absent_nul_safe

theorem nul_empty_safe : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in ¬ NullCharacterNeutralization (model .raw) []
) :=
CWE.NulCharacterExamples.empty_source_safe

theorem nul_missing_trace : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in ∀ input, ¬ NullCharacterNeutralization missingTrace input
) :=
CWE.NulCharacterExamples.missing_trace_safe

theorem nul_first_only_insufficient : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in NullCharacterNeutralization (model .quoteFirst) [7, 0, 8]
) :=
CWE.NulCharacterExamples.nul_after_first_still_changes

theorem nul_requires_source_zero : (
open CWE in ∀ (m : PositionedSpecialElements (List Nat) (List CWE.NeutralizationExamples.Symbol) (List (List Nat)) Nat) input, NullCharacterNeutralization m input → 0 ∈ m.source input
) :=
by intro m input h; exact CWE.nullCharacterNeutralization_requires_source_nul h

theorem case_158_to_138 : (
open CWE in ∀ {Input Wire Meaning : Type} {m : PositionedSpecialElements Input Wire Meaning Nat} {input : Input}, NullCharacterNeutralization m input → ImproperSpecialElementNeutralization m.elements input
) :=
CWE.nullCharacterNeutralization_implies_improperSpecialElementNeutralization

theorem case_138_without_158 : (
open CWE CWE.PositionedElementExamples CWE.NulCharacterExamples in ImproperSpecialElementNeutralization missingTrace.elements [7, 0, 8] ∧ ¬ NullCharacterNeutralization missingTrace [7, 0, 8]
) :=
by
  have changed := CWE.nullCharacterNeutralization_implies_improperSpecialElementNeutralization CWE.NulCharacterExamples.nul_changes
  exact ⟨changed, CWE.NulCharacterExamples.missing_trace_safe _⟩

end VulnologyTests.Proofs.NulCharacter
