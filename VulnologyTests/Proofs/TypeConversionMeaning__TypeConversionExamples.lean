import Vulnology.CWE.TypeConversionMeaning
import VulnologyExamples.TypeConversionExamples

namespace VulnologyTests.Proofs.TypeConversionMeaning__TypeConversionExamples

theorem case_704_and_1474_converted_object_changed_its_identifier : (
open CWE CWE.TypeConversionExamples in let identifies := fun (_ value meaning : Nat) => value = meaning
  IncorrectTypeConversion objectConversion 7 ∧
  NonEquivalentTransformation (objectConversion.representation convertObject identifies identifies) 7
) :=
open CWE CWE.TypeConversionExamples in by
  refine ⟨independent_complete_object_conversion_is_incorrect,
    TypeConversion.incorrectConversion_implies_nonEquivalent independent_complete_object_conversion_is_incorrect
      (fun _ actual => actual.2.2.2) ?_⟩
  intro equivalent
  exact ⟨rfl, rfl, rfl, (equivalent 7).mp rfl⟩

theorem case_704_bad_identifier_can_preserve_the_published_group : (
open CWE CWE.TypeConversionExamples in let group := fun (_ value bucket : Nat) => value / 10 = bucket
  IncorrectTypeConversion objectConversion 7 ∧
  ¬ NonEquivalentTransformation (objectConversion.representation convertObject group group) 7
) :=
open CWE CWE.TypeConversionExamples in by
  refine ⟨independent_complete_object_conversion_is_incorrect, ?_⟩
  intro loss
  exact loss.2.2 (fun _ => Iff.rfl)

end VulnologyTests.Proofs.TypeConversionMeaning__TypeConversionExamples
