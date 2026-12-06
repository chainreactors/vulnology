import VulnologyExamples.ValidationExamples

namespace VulnologyTests.Proofs.ValidationExamples

theorem quantity_accepts_oversized : (
open CWE CWE.ValidationExamples in ImproperQuantityValidation (quantity oversizedCheck) 11
) :=
CWE.ValidationExamples.quantity_accepts_oversized

theorem quantity_fixed : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperQuantityValidation (quantity quantityCheck) input
) :=
CWE.ValidationExamples.quantity_fixed

theorem validation_missing_without_processing : (
open CWE CWE.ValidationExamples in ImproperQuantityValidation (quantity (fun _ => none)) 5
) :=
CWE.ValidationExamples.missing_even_when_not_processed

theorem validation_rejection_is_performed : (
open CWE CWE.ValidationExamples in (quantity quantityCheck).site.check 11 ≠ none ∧ ¬ ImproperQuantityValidation (quantity quantityCheck) 11
) :=
CWE.ValidationExamples.performed_rejection_is_not_missing

theorem validation_not_required : (
open CWE CWE.ValidationExamples in ¬ ImproperInputValidation { site := { site (fun _ : Nat => none) with mustValidate := fun _ => False }, property := fun n => n ≤ 10 } 5
) :=
CWE.ValidationExamples.unnecessary_check_is_not_missing

theorem validation_not_received : (
open CWE CWE.ValidationExamples in ¬ ImproperInputValidation { site := { site (fun _ : Nat => none) with received := fun _ => False }, property := fun n => n ≤ 10 } 5
) :=
CWE.ValidationExamples.unreceived_input_is_not_a_validation_occurrence

theorem validation_false_rejection : (
open CWE CWE.ValidationExamples in ImproperQuantityValidation (quantity (fun _ => some false)) 5
) :=
CWE.ValidationExamples.rejecting_valid_quantity_is_wrong

theorem index_actual_target : (
open CWE CWE.ValidationExamples in ImproperIndexValidation (indices otherTargetCheck) ⟨1,1,2⟩
) :=
CWE.ValidationExamples.index_checks_actual_target

theorem index_negative : (
open CWE CWE.ValidationExamples in ImproperIndexValidation (indices missingLowerBound) ⟨2,-1,2⟩
) :=
CWE.ValidationExamples.negative_index_is_not_in_bounds

theorem index_fixed : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperIndexValidation (indices indexCheck) input
) :=
CWE.ValidationExamples.indices_fixed

theorem syntax_malformed : (
open CWE CWE.ValidationExamples in ImproperSyntaxValidation (grammar (fun _ => some true)) [1,2]
) :=
CWE.ValidationExamples.malformed_is_not_valid_syntax

theorem syntax_fixed : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperSyntaxValidation (grammar syntaxCheck) input
) :=
CWE.ValidationExamples.syntax_fixed

theorem type_claimed_is_not_actual : (
open CWE CWE.ValidationExamples in ImproperTypeValidation (types claimedTypeCheck) ⟨.number, .text "7"⟩
) :=
CWE.ValidationExamples.claimed_type_is_not_actual_type

theorem type_fixed : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperTypeValidation (types actualTypeCheck) input
) :=
CWE.ValidationExamples.types_fixed

theorem quantity_is_not_consistency : (
open CWE CWE.ValidationExamples in ¬ ImproperQuantityValidation (quantity quantityCheck) 1 ∧ ImproperConsistencyValidation (consistency quantityOnlyCheck) (1,[])
) :=
CWE.ValidationExamples.valid_quantity_does_not_establish_consistency

theorem consistency_fixed : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperConsistencyValidation (consistency consistencyCheck) input
) :=
CWE.ValidationExamples.consistency_fixed

theorem equivalence_unsafe_alias : (
open CWE CWE.ValidationExamples in ImproperEquivalenceValidation (aliases spellingCheck) 10
) :=
CWE.ValidationExamples.spelling_misses_unsafe_equivalence

theorem equivalence_fixed : (
open CWE CWE.ValidationExamples in ∀ input, ¬ ImproperEquivalenceValidation (aliases resolvedCheck) input
) :=
CWE.ValidationExamples.aliases_fixed

theorem case_20_additional_property_without_1284 : (
open CWE CWE.ValidationExamples in let p := ({ site := site quantityOnlyCheck, extract := Prod.fst, valid := fun n => n ≤ 10 } : ProjectedValidation Record Nat); let input := ((1, []) : Record); ImproperInputValidation (p.validation.requiringAlso (fun r => r.1 = r.2.length)) input ∧ ¬ ImproperQuantityValidation p input
) :=
open CWE CWE.ValidationExamples in accepted_without_additional_requirement ⟨trivial, trivial, trivial⟩ rfl (by decide) (by decide)

theorem case_20_additional_property_without_1285 : (
open CWE CWE.ValidationExamples in let p := indices indexCheck; let input := (⟨2, 1, 9⟩ : IndexInput); ImproperInputValidation (p.validation.requiringAlso (fun i => i.checkedLength = i.targetLength)) input ∧ ¬ ImproperIndexValidation p input
) :=
open CWE CWE.ValidationExamples in accepted_without_additional_requirement ⟨trivial, trivial, trivial⟩ rfl (by decide) (by decide)

theorem case_20_additional_property_without_1286 : (
open CWE CWE.ValidationExamples in let p := grammar syntaxCheck; let input := ([11] : List Nat); ImproperInputValidation (p.validation.requiringAlso (fun xs => xs.all (· ≤ 10) = true)) input ∧ ¬ ImproperSyntaxValidation p input
) :=
open CWE CWE.ValidationExamples in accepted_without_additional_requirement ⟨trivial, trivial, trivial⟩ rfl (⟨11, rfl⟩) (by decide)

theorem case_20_additional_property_without_1287 : (
open CWE CWE.ValidationExamples in let p := types actualTypeCheck; let input := (⟨.text, .number 3⟩ : TypedInput); ImproperInputValidation (p.validation.requiringAlso (fun i => i.claimed = i.value.tag)) input ∧ ¬ ImproperTypeValidation p input
) :=
open CWE CWE.ValidationExamples in accepted_without_additional_requirement ⟨trivial, trivial, trivial⟩ rfl (⟨.number, rfl, rfl⟩) (by decide)

theorem case_20_additional_property_without_1288 : (
open CWE CWE.ValidationExamples in let p := consistency consistencyCheck; let input := ((11, List.replicate 11 0) : Record); ImproperInputValidation (p.validation.requiringAlso (fun r => r.1 ≤ 10)) input ∧ ¬ ImproperConsistencyValidation p input
) :=
open CWE CWE.ValidationExamples in accepted_without_additional_requirement ⟨trivial, trivial, trivial⟩ rfl rfl (by decide)

theorem case_20_additional_property_without_1289 : (
open CWE CWE.ValidationExamples in let p := aliases resolvedCheck; let input := (11 : Nat); ImproperInputValidation (p.validation.requiringAlso (fun n => n < 10)) input ∧ ¬ ImproperEquivalenceValidation p input
) :=
open CWE CWE.ValidationExamples in accepted_without_additional_requirement ⟨trivial, trivial, trivial⟩ rfl (by intro resource resolved forbidden; exact (by decide : (11 : Nat) % 10 ≠ 0) (resolved.symm.trans forbidden)) (by decide)

end VulnologyTests.Proofs.ValidationExamples
