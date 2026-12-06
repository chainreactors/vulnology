import VulnologyExamples.CaseResourceExamples

namespace VulnologyTests.Proofs.CaseResourceExamples

theorem case_resource_missed_actual : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate exactProgram (request insensitive) = .ran missed
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in missed_actual

theorem case_resource_overmatch_actual : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate foldedProgram (request sensitive) = .ran overmatched
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in overmatched_actual

theorem case_resource_found_actual : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate foldedProgram (request insensitive) = .ran found
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in found_actual

theorem case_resource_distinguished_actual : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate exactProgram (request sensitive) = .ran distinguished
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in distinguished_actual

theorem case_resource_property_actual : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate exactProgram (request insensitive .determineExistence) = .ran property
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in property_actual

theorem case_resource_missed_case_insensitive : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ImproperHandlingOfCaseSensitivity (model exactProgram (request insensitive) missed missed_actual) ()
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in missed_case_insensitive_resource

theorem case_resource_folded_case_sensitive : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ImproperHandlingOfCaseSensitivity (model foldedProgram (request sensitive) overmatched overmatched_actual) ()
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in folded_case_sensitive_resource

theorem case_resource_property_inconsistent : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ImproperHandlingOfCaseSensitivity (model exactProgram (request insensitive .determineExistence) property property_actual) ()
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in incorrect_resource_property

theorem case_resource_correct_insensitive : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ¬ImproperHandlingOfCaseSensitivity (model foldedProgram (request insensitive) found found_actual) ()
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in correct_insensitive_excluded

theorem case_resource_correct_sensitive : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ¬ImproperHandlingOfCaseSensitivity (model exactProgram (request sensitive) distinguished distinguished_actual) ()
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in correct_sensitive_excluded

theorem case_resource_unrelated_actual : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate unrelatedProgram (request insensitive) = .ran unrelated
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in unrelated_actual

theorem case_resource_unrelated_not_causal : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ¬ImproperHandlingOfCaseSensitivity (model unrelatedProgram (request insensitive) unrelated unrelated_actual) ()
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in unrelated_error_not_repaired_by_case

theorem case_resource_constant_not_comparison : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate (.constant (.opened 4)) (request insensitive) = .returned (.opened 4)
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in constant_is_not_comparison

theorem case_resource_unknown_name : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate foldedProgram ⟨1,none,some insensitive,.openResource⟩ = .error .unknownName
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in unknown_name_explicit

theorem case_resource_unknown_target : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate foldedProgram ⟨1,some lower,none,.openResource⟩ = .error .unknownTarget
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in unknown_target_explicit

theorem case_resource_invalid_name : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate foldedProgram ⟨1,some [256],some insensitive,.openResource⟩ = .error .invalidNameByte
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in invalid_name_explicit

theorem case_resource_invalid_canonical : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate foldedProgram ⟨1,some lower,some ⟨1,[256],.asciiInsensitive⟩,.openResource⟩ = .error .invalidCanonicalByte
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in invalid_canonical_explicit

theorem case_resource_known_empty : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in evaluate exactProgram ⟨1,some [],some ⟨3,[],.sensitive⟩,.openResource⟩ = .ran ⟨[],⟨3,[],.sensitive⟩,.openResource,.sensitive,.normal,true,.opened 3⟩
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in empty_name_is_known

theorem case_resource_errors_preserve_history : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ∀ history : List Audit, (execute (evaluate foldedProgram) ⟨91,none,some insensitive,.openResource⟩ history).2 = history ++ [⟨91,.error .unknownName⟩]
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in errors_keep_history

theorem case_resource_all_legal_operations : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ∀ name target occurrence action policy continuation, validName name = true → validName target.canonical = true → evaluate (.compare policy continuation) ⟨occurrence,some name,some target,action⟩ = .ran ⟨name,target,action,policy,continuation,equivalent policy name target.canonical,consume continuation target action (equivalent policy name target.canonical)⟩
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in legal_comparison_available

theorem case_resource_actual_event_comparison : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ∀ policy continuation request event, evaluate (.compare policy continuation) request = .ran event → event.policy = policy ∧ event.result = equivalent policy event.name event.target.canonical ∧ event.behavior = consume continuation event.target event.action event.result
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in @event_comparison

theorem case_resource_fold_bytes_bounded : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ∀ byte, byte < 256 → foldByte byte < 256
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in @folded_byte_is_bounded

theorem case_resource_fold_names_bounded : (
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in ∀ name, validName name = true → ∀ byte ∈ foldName name, byte < 256
) :=
open CWE CWE.CaseResourceRuntime CWE.CaseResourceExamples in @folded_names_are_bytes

end VulnologyTests.Proofs.CaseResourceExamples
