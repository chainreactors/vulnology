import Vulnology.CWE.DecodingMultiplicity
import VulnologyExamples.UrlDecodingExamples

namespace VulnologyTests.Proofs.DecodingMultiplicity__UrlDecodingExamples

theorem case_174_and_675_repeat_at_the_same_once_only_decoding_layer : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in let m := model (run twice (some sources))
  let onceOnly := fun (origin : Nat) (operation : Nat × Dialect) => origin = 7 ∧ operation = (0, .uriComponent)
  DoubleDecodingOfSameData m 7 ∧ MultipleOperationsInSingleOperationContext (m.operations onceOnly) 7 (0, .uriComponent) event1
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in by
  refine ⟨derived_double, ?_⟩
  rw [twice_actual]
  refine ⟨⟨rfl,rfl⟩, ?_, event0, by decide, ?_⟩ <;>
    simp [DecodingOccurrences.operations, model, DataTransformation.Applied, event0, event1]

theorem case_174_repeatable_decoding_permits_both_observed_applications : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in let m := model (run twice (some sources))
  DoubleDecodingOfSameData m 7 ∧ ∀ operation event,
    ¬ MultipleOperationsInSingleOperationContext (m.operations (fun _ _ => False)) 7 operation event
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in ⟨derived_double, fun _ _ => repeatable_excludes_singleOperationViolation id⟩

theorem case_675_decoding_separate_layers_does_not_repeat_the_operation : (
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in let m := model (run nested (some sources))
  ∀ operation event, ¬ MultipleOperationsInSingleOperationContext (m.operations (fun _ _ => True)) 7 operation event
) :=
open CWE CWE.UrlByteCodec CWE.UrlDecodingRuntime CWE.UrlDecodingExamples in fun _ _ violation => nested_no_double 7 (DecodingOccurrences.repeatedOperation_requires_doubleDecoding violation)

end VulnologyTests.Proofs.DecodingMultiplicity__UrlDecodingExamples
