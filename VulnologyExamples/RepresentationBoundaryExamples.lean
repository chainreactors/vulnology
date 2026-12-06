import Vulnology.Mod.RepresentationTransformation
import VulnologyExamples.NeutralizationExamples

/-! Reuse the existing token grammar and encoder instead of introducing a
second interpretation of quoting. The decoding example additionally shows
that flattening preserves elements while losing the represented structure. -/
namespace CWE.RepresentationExamples

open NeutralizationExamples

abbrev rendering (render : List Nat → List Symbol) :
    RepresentationTransformation (List Nat) (List Nat) (List Symbol) (List (List Nat)) where
  transformation := {
    inScope := fun _ => True
    input := id
    output := render
    performed := fun _ input output => output = render input
    required := fun input output => parse output = [input] }
  sourceMeaning := fun _ input meaning => meaning = [input]
  targetMeaning := fun _ output meaning => meaning = parse output

abbrev encoder (render : List Nat → List Symbol) :
    CodingTransformation (List Nat) (List Nat) (List Symbol) (List (List Nat)) where
  representation := rendering render
  direction := .encode

theorem raw_loses_original_meaning : NonEquivalentTransformation (rendering raw) [7, 0, 8] :=
  lostMeaning_implies_nonEquivalentTransformation trivial rfl
    (meaning := [[7, 0, 8]]) rfl (by decide)

theorem raw_introduces_control_meaning : NonEquivalentTransformation (rendering raw) [7, 0, 8] :=
  introducedMeaning_implies_nonEquivalentTransformation trivial rfl
    (meaning := [[7], [8]]) rfl (by decide)

theorem raw_is_improper_encoding : ImproperEncodingOrDecoding (encoder raw) [7, 0, 8] :=
  raw_loses_original_meaning

theorem quoted_preserves_all_meanings (input : List Nat) : (rendering quoted).Equivalent input := by
  intro meaning
  change meaning = [input] ↔ meaning = parse (quoted input)
  rw [quoted_preserves_interpretation]

theorem quoted_all_inputs_equivalent (input : List Nat) :
    ¬ NonEquivalentTransformation (rendering quoted) input :=
  meaningPreservation_excludes_nonEquivalentTransformation
    (fun current _ _ => quoted_preserves_all_meanings current) input

theorem quoted_all_inputs_proper_encoding (input : List Nat) :
    ¬ ImproperEncodingOrDecoding (encoder quoted) input := quoted_all_inputs_equivalent input

abbrev noConversion : RepresentationTransformation
    (List Nat) (List Nat) (List Symbol) (List (List Nat)) :=
  { rendering raw with transformation := {
      (rendering raw).transformation with performed := fun _ _ _ => False } }

theorem unperformed_change_is_not_a_defect : ¬ NonEquivalentTransformation noConversion [7, 0, 8] :=
  fun h => h.2.1

abbrev flattenedDecoder : CodingTransformation
    (List Symbol) (List Symbol) (List Nat) (List (List Nat)) where
  representation := {
    transformation := {
      inScope := fun _ => True
      input := id
      output := fun input => (parse input).flatten
      performed := fun _ input output => output = (parse input).flatten
      required := fun input output => [output] = parse input }
    sourceMeaning := fun _ input meaning => meaning = parse input
    targetMeaning := fun _ output meaning => meaning = [output] }
  direction := .decode

theorem decoding_loses_structure :
    ImproperEncodingOrDecoding flattenedDecoder [.literal 7, .separator, .literal 8] :=
  lostMeaning_implies_nonEquivalentTransformation trivial rfl
    (meaning := [[7], [8]]) rfl (by decide)

abbrev structuredDecoder : CodingTransformation
    (List Symbol) (List Symbol) (List (List Nat)) (List (List Nat)) where
  representation := {
    transformation := {
      inScope := fun _ => True
      input := id
      output := parse
      performed := fun _ input output => output = parse input
      required := fun input output => output = parse input }
    sourceMeaning := fun _ input meaning => meaning = parse input
    targetMeaning := fun _ output meaning => meaning = output }
  direction := .decode

theorem structured_decoding_preserves_all_inputs (input : List Symbol) :
    ¬ ImproperEncodingOrDecoding structuredDecoder input :=
  meaningPreservation_excludes_nonEquivalentTransformation
    (fun _ _ _ _ => Iff.rfl) input

/-- Looking only at the flattened elements would miss the decoding error. -/
theorem decoding_preserves_elements_but_not_meaning :
    (parse [.literal 7, .separator, .literal 8]).flatten = [7, 8] ∧
      parse [.literal 7, .separator, .literal 8] ≠ [[7, 8]] := by decide

end CWE.RepresentationExamples
