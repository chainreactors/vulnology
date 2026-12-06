import Vulnology.Mod.ArrayIndex

namespace VulnologyTests.Proofs.ArrayIndex

theorem array_wrong_bounds : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ImproperArrayIndexValidation (arrays checkOtherArray) ⟨0, 4, false⟩
) :=
CWE.ArrayIndexExamples.wrong_array_bounds

theorem array_correct_checks : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ∀ input, ¬ ImproperArrayIndexValidation (arrays checkIndex) input
) :=
CWE.ArrayIndexExamples.correct_for_all_inputs

theorem array_missing_without_access : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ImproperArrayIndexValidation (arrays (fun _ => none)) ⟨0, 1, false⟩ ∧ ¬ ImproperBufferBounds (addressOnly extents) ⟨0, 1, false⟩
) :=
CWE.ArrayIndexExamples.missing_check_without_memory_access

theorem array_trusted_input : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ImproperIndexValidation trustedInput.index ⟨0, 1, false⟩ ∧ ¬ ImproperArrayIndexValidation trustedInput ⟨0, 1, false⟩
) :=
CWE.ArrayIndexExamples.missing_trusted_check_is_not_129

theorem array_unrelated_influence : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ¬ ImproperArrayIndexValidation unrelatedInfluence ⟨0, 1, false⟩
) :=
CWE.ArrayIndexExamples.unrelated_index_influence_is_not_129

theorem array_other_target_use : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ¬ ImproperArrayIndexValidation otherUse ⟨0, 1, false⟩
) :=
CWE.ArrayIndexExamples.unused_array_target_is_not_129

theorem array_enforced_all_inputs : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ∀ input, ¬ ImproperBufferBounds enforced input
) :=
CWE.ArrayIndexExamples.enforced_all_inputs_safe

theorem array_correct_but_ignored : (
open CWE CWE.BufferExamples CWE.ArrayIndexExamples in ¬ ImproperArrayIndexValidation (arrays checkIndex) ⟨0, 4, false⟩ ∧ OutOfBoundsRead (raw extents) ⟨0, 4, false⟩
) :=
CWE.ArrayIndexExamples.ignoring_correct_check_is_unsafe

theorem case_129_to_1285 : (
open CWE in ∀ {I A : Type} {m : ArrayIndexValidation I A} {i : I}, ImproperArrayIndexValidation m i → ImproperIndexValidation m.index i
) :=
CWE.improperArrayIndexValidation_implies_improperIndexValidation

theorem case_129_to_20 : (
open CWE in ∀ {I A : Type} {m : ArrayIndexValidation I A} {i : I}, ImproperArrayIndexValidation m i → ImproperInputValidation m.index.validation i
) :=
CWE.improperArrayIndexValidation_implies_improperIndexValidation

theorem case_20_without_129 : (
open CWE CWE.ArrayIndexExamples in ImproperInputValidation trustedInput.index.validation ⟨0, 1, false⟩ ∧ ¬ ImproperArrayIndexValidation trustedInput ⟨0, 1, false⟩
) :=
CWE.ArrayIndexExamples.missing_trusted_check_is_not_129

end VulnologyTests.Proofs.ArrayIndex
