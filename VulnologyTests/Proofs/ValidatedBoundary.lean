import Vulnology.Mod.ValidatedBoundary

namespace VulnologyTests.Proofs.ValidatedBoundary

theorem validated_filter_safe : (
open CWE CWE.NeutralizationExamples CWE.ValidatedBoundaryExamples in ∀ input, ¬ ImproperNeutralization filteredFlow input
) :=
CWE.ValidatedBoundaryExamples.validated_filter_is_safe

theorem validated_raw_equals_quoted : (
open CWE CWE.NeutralizationExamples CWE.ValidatedBoundaryExamples in ∀ input, 0 ∉ input → raw input = quoted input
) :=
by
  intro input noZero
  exact CWE.ValidatedBoundaryExamples.raw_eq_quoted_without_separator noZero

theorem validated_check_without_gate : (
open CWE CWE.NeutralizationExamples CWE.ValidatedBoundaryExamples in (∀ input, ¬ ImproperInputValidation validator input) ∧ ImproperNeutralization (flow raw) [7,0,8]
) :=
CWE.ValidatedBoundaryExamples.correct_check_without_gate_is_not_safety

theorem validated_property_insufficient : (
open CWE CWE.NeutralizationExamples CWE.ValidatedBoundaryExamples in (∀ input, ¬ ImproperInputValidation lengthValidator input) ∧ (∀ input wire, lengthBoundedFlow.produced input wire → lengthValidator.site.check input = some true) ∧ ImproperNeutralization lengthBoundedFlow [7,0,8]
) :=
CWE.ValidatedBoundaryExamples.enforced_quantity_is_not_sufficient

theorem encoded_missing_validation : (
open CWE CWE.NeutralizationExamples CWE.ValidatedBoundaryExamples in (∀ input, ¬ ImproperNeutralization (flow quoted) input) ∧ ImproperInputValidation missingValidation [7,0,8]
) :=
CWE.ValidatedBoundaryExamples.safe_encoding_does_not_fill_missing_check

theorem case_20_to_707_accepted_input_reaches_the_message_contract : (
open CWE in ∀ {I W M : Type} (check : InputValidation I) (flow : MessageFlow I W M)
    (input : I) (wire : W) (result : Option M),
  check.site.check input = some true → flow.inScope input →
  flow.produced input wire → flow.interpret wire result →
  (flow.SafeResult input result → check.property input) →
  ImproperInputValidation check input → ImproperNeutralization flow input
) :=
by
  intro I W M check flow input wire result accepted scope produced interpreted contract bad
  refine ⟨scope, wire, result, produced, interpreted, fun safe => bad.2 ?_⟩
  exact ⟨true, accepted, ⟨fun _ => contract safe, fun _ => rfl⟩⟩

end VulnologyTests.Proofs.ValidatedBoundary
