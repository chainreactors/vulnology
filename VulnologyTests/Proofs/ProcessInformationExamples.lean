import VulnologyExamples.ProcessInformationExamples

namespace VulnologyTests.Proofs.ProcessInformationExamples

theorem process_information_env_only_has_real_storage_without_invocation_or_metadata_evidence : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate envOnly).error = none ∧ (evaluate envOnly).context = some envOnlyContext ∧
    (evaluate envOnly).state.environment = [secret] ∧
    (evaluate envOnly).state.storage = [assignedSecret] ∧
    (evaluate envOnly).state.invocations = [] ∧ (evaluate envOnly).state.trace = [.environmentAssigned]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in env_only_has_real_storage_without_invocation_or_metadata_evidence

theorem process_information_env_only_526 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in CleartextSensitiveEnvironmentVariable (environmentModel envOnly envOnlyContext (by rfl)) 0
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in env_only_526

theorem process_information_env_only_no_214 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ occurrence : Nat, ¬ VisibleSensitiveProcessInvocation (invocationModel envOnly envOnlyContext (by rfl)) occurrence
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in env_only_no_214

theorem process_information_actual_argument_invocation_without_read : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate argumentRequest).error = none ∧
    (evaluate argumentRequest).state.invocations = [argumentInvocation] ∧
    (evaluate argumentRequest).state.readings = [] ∧ (evaluate argumentRequest).state.storage = []
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in actual_argument_invocation_without_read

theorem process_information_actual_argument_214 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in VisibleSensitiveProcessInvocation (invocationModel argumentRequest context (by rfl)) 0
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in actual_argument_214

theorem process_information_actual_other_element_214 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in VisibleSensitiveProcessInvocation (invocationModel otherRequest context (by rfl)) 0
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in actual_other_element_214

theorem process_information_actual_environment_inheritance_and_read : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {inheritedRequest with commands := some [.invoke 2 1 (some .all) [] [],.inspect 3 2 .environment,.recover 3 2 .environment]};
    (evaluate request).error = none ∧
    (evaluate request).state.environment = [secret,childSecret] ∧
    (evaluate request).state.storage = [initialSecret,inheritedSecret] ∧
    (evaluate request).state.invocations = [envInvocation] ∧ readValues (evaluate request) = [7]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in actual_environment_inheritance_and_read

theorem process_information_actual_inherited_env_214_without_read : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in VisibleSensitiveProcessInvocation (invocationModel inheritedRequest context (by rfl)) 2
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in actual_inherited_env_214_without_read

theorem process_information_initial_environment_without_new_assignment_is_526 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in CleartextSensitiveEnvironmentVariable (environmentModel inheritedRequest context (by rfl)) 0
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in initial_environment_without_new_assignment_is_526

theorem process_information_inherited_environment_is_actual_storage_526 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in CleartextSensitiveEnvironmentVariable (environmentModel inheritedRequest context (by rfl)) 1
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in inherited_environment_is_actual_storage_526

theorem process_information_protected_metadata_does_not_hide_actual_526 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in CleartextSensitiveEnvironmentVariable (environmentModel protectedRequest protectedContext (by rfl)) 1
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in protected_metadata_does_not_hide_actual_526

theorem process_information_protected_metadata_excludes_214 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ occurrence : Nat, ¬ VisibleSensitiveProcessInvocation (invocationModel protectedRequest protectedContext (by rfl)) occurrence
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in protected_metadata_excludes_214

theorem process_information_ideal_encryption_still_exposes_ciphertext_but_not_plain_information : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := { idealRequest with
      commands := some [.setEnvironment 1 100 (expression (.idealSealed 50)),.invoke 2 1 (some .all) [] [],.inspect 3 2 .environment]};
    (evaluate request).error = none ∧ readValues (evaluate request) = [] ∧
    (evaluate request).state.readings = [⟨3,2,.environment,.visible [representedElement (.idealSealed 50 7)]⟩] ∧
    (evaluate request).state.trace = [.environmentAssigned,.environmentInherited,.invoked,.metadataVisible .environment]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ideal_encryption_still_exposes_ciphertext_but_not_plain_information

theorem process_information_ideal_protection_preserves_legitimate_owner_read : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := { idealRequest with
      commands := some [.setEnvironment 1 100 (expression (.idealSealed 50)),.invoke 2 1 (some .all) [] [],.inspect 2 2 .environment,.recover 2 2 .environment]};
    (evaluate request).error = none ∧ readValues (evaluate request) = [7]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ideal_protection_preserves_legitimate_owner_read

theorem process_information_ideal_metadata_has_no_214 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ occurrence : Nat, ¬ VisibleSensitiveProcessInvocation (invocationModel idealRequest context (by rfl)) occurrence
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ideal_metadata_has_no_214

theorem process_information_ideal_environment_has_no_526 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ occurrence : Nat, ¬ CleartextSensitiveEnvironmentVariable (environmentModel idealRequest context (by rfl)) occurrence
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ideal_environment_has_no_526

theorem process_information_weak_encryption_is_not_526 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ occurrence : Nat, ¬ CleartextSensitiveEnvironmentVariable (environmentModel weakRequest context (by rfl)) occurrence
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in weak_encryption_is_not_526

theorem process_information_empty_invocation_avoids_unrelated_parent_visibility_and_keys : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate emptyInvocation).error = none ∧
    (evaluate emptyInvocation).state.invocations = [⟨0,target,[],[],none⟩] ∧
    (evaluate emptyInvocation).state.trace = [.invoked]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in empty_invocation_avoids_unrelated_parent_visibility_and_keys

theorem process_information_empty_invocation_has_no_214 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ occurrence : Nat, ¬ VisibleSensitiveProcessInvocation (invocationModel emptyInvocation emptyContext (by rfl)) occurrence
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in empty_invocation_has_no_214

theorem process_information_unknown_key_table_does_not_block_cleartext : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate rawUnknownKeys).error = none ∧
    (evaluate rawUnknownKeys).state.invocations = [rawUnknownInvocation]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_key_table_does_not_block_cleartext

theorem process_information_unknown_keys_preserve_actual_ciphertext_reading_and_prior_effects : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate partialReading).error = some .unknownKeys ∧
    (evaluate partialReading).state.readings = [⟨2,2,.environment,.visible [representedElement (.idealSealed 50 7)]⟩] ∧
    (evaluate partialReading).state.recoveries = [] ∧
    (evaluate partialReading).state.storage.length = 2 ∧
    (evaluate partialReading).state.environment.length = 2 ∧
    (evaluate partialReading).state.errors = [.unknownKeys] ∧
    (evaluate partialReading).state.trace = [.environmentAssigned,.environmentInherited,.invoked,
      .metadataVisible .environment,.failed .unknownKeys]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_keys_preserve_actual_ciphertext_reading_and_prior_effects

theorem process_information_known_empty_keys_are_distinct_from_unknown : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate {idealRequest with knownKeys := some []}).error = none ∧
    (evaluate {idealRequest with knownKeys := none}).error = some .unknownKeys ∧
    (evaluate {idealRequest with knownKeys := none}).state.storage.length = 1 ∧
    (evaluate {idealRequest with knownKeys := none}).state.invocations = []
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in known_empty_keys_are_distinct_from_unknown

theorem process_information_env_only_reads_are_not_invocations : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate initialClearRead).error = none ∧ readValues (evaluate initialClearRead) = [7] ∧
    (evaluate initialClearRead).state.invocations = []
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in env_only_reads_are_not_invocations

theorem process_information_selected_inheritance_copies_only_actual_selected_binding : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate selectedRequest).error = none ∧
    (evaluate selectedRequest).state.environment = [secret,⟨1,101,[.clear 9]⟩,childSecret] ∧
    ((evaluate selectedRequest).state.invocations.map Invocation.elements) = [[envElement]]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in selected_inheritance_copies_only_actual_selected_binding

theorem process_information_remove_does_not_erase_prior_storage_history : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in (evaluate unsetRequest).error = none ∧ (evaluate unsetRequest).state.environment = [] ∧
    (evaluate unsetRequest).state.storage = [assignedSecret] ∧
    ((evaluate unsetRequest).state.invocations.map Invocation.elements) = [[]]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in remove_does_not_erase_prior_storage_history

theorem process_information_removed_environment_still_has_historical_526 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in CleartextSensitiveEnvironmentVariable (environmentModel unsetRequest context (by rfl)) 0
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in removed_environment_still_has_historical_526

theorem process_information_no_inheritance_does_not_create_214_from_parent_environment : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {inheritedRequest with commands := some [.invoke 2 1 (some .none) [] []]};
    (evaluate request).error = none ∧ (evaluate request).state.environment = [secret] ∧
    ((evaluate request).state.invocations.map Invocation.elements) = [[]]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in no_inheritance_does_not_create_214_from_parent_environment

theorem process_information_public_encoding_is_actual_unencrypted_environment_526 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in CleartextSensitiveEnvironmentVariable (environmentModel encodedRequest context (by rfl)) 0
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in public_encoding_is_actual_unencrypted_environment_526

theorem process_information_unknown_keys_cleartext_is_214 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in VisibleSensitiveProcessInvocation (invocationModel rawUnknownKeys unknownKeyContext (by rfl)) 0
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_keys_cleartext_is_214

theorem process_information_public_encoding_is_214 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in VisibleSensitiveProcessInvocation (invocationModel encodedRequest context (by rfl)) 2
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in public_encoding_is_214

theorem process_information_weak_cipher_is_214 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in VisibleSensitiveProcessInvocation (invocationModel weakRequest context (by rfl)) 2
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in weak_cipher_is_214

theorem process_information_leaked_key_is_214 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in VisibleSensitiveProcessInvocation (invocationModel leakedIdeal leakedContext (by rfl)) 2
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in leaked_key_is_214

theorem process_information_leaked_key_does_not_make_encryption_cleartext : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ occurrence : Nat, ¬ CleartextSensitiveEnvironmentVariable (environmentModel leakedIdeal leakedContext (by rfl)) occurrence
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in leaked_key_does_not_make_encryption_cleartext

theorem process_information_first_error_records_complete_prior_history : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := referenceRequest [.setEnvironment 1 100 (expression .clear),
      .inspect 3 1 .environment,.recover 3 1 .environment,.removeEnvironment 1 101,
      .removeEnvironment 1 100];
    (evaluate request).error = some .environmentNotFound ∧
    (evaluate request).state.environment = [secret] ∧ readValues (evaluate request) = [7] ∧
    (evaluate request).state.trace = [.environmentAssigned,.metadataVisible .environment,
      .recovered .environment,.failed .environmentNotFound]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in first_error_records_complete_prior_history

theorem process_information_audit_redacts_distinct_sensitive_payloads_but_keeps_private_results : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let left := referenceRequest [.setEnvironment 1 100 (expression .clear)];
    let right := {left with values := some [(1,8),(2,8)]};
    summarize (evaluate left) = summarize (evaluate right) ∧
    (evaluate left).state.environment ≠ (evaluate right).state.environment ∧
    (execute evaluate left [⟨1,summarize (evaluate right)⟩]).2 =
      [⟨1,summarize (evaluate right)⟩,⟨214,summarize (evaluate left)⟩]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in audit_redacts_distinct_sensitive_payloads_but_keeps_private_results

theorem process_information_unknown_processes_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with processes := none};
    (evaluate request).error = some (.unknownProcesses) ∧
    (evaluate request).state.errors = [.unknownProcesses] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownProcesses))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_processes_is_logged

theorem process_information_unknown_environment_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with environment := none};
    (evaluate request).error = some (.unknownEnvironment) ∧
    (evaluate request).state.errors = [.unknownEnvironment] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownEnvironment))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_environment_is_logged

theorem process_information_unknown_commands_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with commands := none};
    (evaluate request).error = some (.unknownCommands) ∧
    (evaluate request).state.errors = [.unknownCommands] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownCommands))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_commands_is_logged

theorem process_information_unknown_values_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with values := none};
    (evaluate request).error = some (.unknownValues) ∧
    (evaluate request).state.errors = [.unknownValues] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownValues))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_values_is_logged

theorem process_information_unknown_sensitivity_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with sensitivity := none};
    (evaluate request).error = some (.unknownSensitivity) ∧
    (evaluate request).state.errors = [.unknownSensitivity] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownSensitivity))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_sensitivity_is_logged

theorem process_information_duplicate_reference_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with processes := some [parent,parent]};
    (evaluate request).error = some (.duplicateProcessReference) ∧
    (evaluate request).state.errors = [.duplicateProcessReference] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.duplicateProcessReference))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in duplicate_reference_is_logged

theorem process_information_duplicate_os_pid_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with processes := some [parent,{parent with reference := 9}]};
    (evaluate request).error = some (.duplicateOSPid) ∧
    (evaluate request).state.errors = [.duplicateOSPid] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.duplicateOSPid))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in duplicate_os_pid_is_logged

theorem process_information_duplicate_environment_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with environment := some [secret,secret]};
    (evaluate request).error = some (.duplicateEnvironmentBinding) ∧
    (evaluate request).state.errors = [.duplicateEnvironmentBinding] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.duplicateEnvironmentBinding))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in duplicate_environment_is_logged

theorem process_information_duplicate_values_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with values := some [(1,7),(1,8)]};
    (evaluate request).error = some (.construction .ambiguousInformation) ∧
    (evaluate request).state.errors = [.construction .ambiguousInformation] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.construction .ambiguousInformation))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in duplicate_values_is_logged

theorem process_information_duplicate_sensitivity_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with sensitivity := some [(7,true),(7,false)]};
    (evaluate request).error = some (.ambiguousSensitivity) ∧
    (evaluate request).state.errors = [.ambiguousSensitivity] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.ambiguousSensitivity))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in duplicate_sensitivity_is_logged

theorem process_information_duplicate_visibility_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with visibility := some [(((1,2),.argument),true),(((1,2),.argument),false)]};
    (evaluate request).error = some (.ambiguousVisibility) ∧
    (evaluate request).state.errors = [.ambiguousVisibility] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.ambiguousVisibility))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in duplicate_visibility_is_logged

theorem process_information_duplicate_keys_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with knownKeys := some [(2,50),(2,50)]};
    (evaluate request).error = some (.duplicateKeyCapability) ∧
    (evaluate request).state.errors = [.duplicateKeyCapability] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.duplicateKeyCapability))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in duplicate_keys_is_logged

theorem process_information_unknown_metadata_process_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with visibility := some [(((99,2),.argument),true)]};
    (evaluate request).error = some (.unknownMetadataProcess) ∧
    (evaluate request).state.errors = [.unknownMetadataProcess] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownMetadataProcess))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_metadata_process_is_logged

theorem process_information_unknown_capability_process_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with knownKeys := some [(99,50)]};
    (evaluate request).error = some (.unknownCapabilityProcess) ∧
    (evaluate request).state.errors = [.unknownCapabilityProcess] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownCapabilityProcess))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_capability_process_is_logged

theorem process_information_unknown_actual_classification_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {envOnly with sensitivity := some [(0,false)]};
    (evaluate request).error = some (.unknownSensitivity) ∧
    (evaluate request).state.errors = [.unknownSensitivity] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownSensitivity))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_actual_classification_is_logged

theorem process_information_unknown_needed_visibility_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {argumentRequest with visibility := none};
    (evaluate request).error = some (.unknownVisibility) ∧
    (evaluate request).state.errors = [.unknownVisibility] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownVisibility))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_needed_visibility_is_logged

theorem process_information_unknown_inheritance_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := referenceRequest [.invoke 2 1 none [] []];
    (evaluate request).error = some (.unknownInheritance) ∧
    (evaluate request).state.errors = [.unknownInheritance] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownInheritance))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in unknown_inheritance_is_logged

theorem process_information_duplicate_inheritance_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {inheritedRequest with commands := some [.invoke 2 1 (some (.selected [100,100])) [] []]};
    (evaluate request).error = some (.duplicateInheritance) ∧
    (evaluate request).state.errors = [.duplicateInheritance] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.duplicateInheritance))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in duplicate_inheritance_is_logged

theorem process_information_missing_selected_binding_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {inheritedRequest with commands := some [.invoke 2 1 (some (.selected [101])) [] []]};
    (evaluate request).error = some (.environmentNotFound) ∧
    (evaluate request).state.errors = [.environmentNotFound] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.environmentNotFound))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in missing_selected_binding_is_logged

theorem process_information_missing_parent_when_inherited_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := referenceRequest [.invoke 2 999 (some .all) [] []];
    (evaluate request).error = some (.processNotFound) ∧
    (evaluate request).state.errors = [.processNotFound] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.processNotFound))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in missing_parent_when_inherited_is_logged

theorem process_information_missing_actual_process_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := referenceRequest [.setEnvironment 99 100 (expression .clear)];
    (evaluate request).error = some (.processNotFound) ∧
    (evaluate request).state.errors = [.processNotFound] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.processNotFound))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in missing_actual_process_is_logged

theorem process_information_recovery_requires_actual_reading_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := referenceRequest [.recover 3 2 .environment];
    (evaluate request).error = some (.readingNotAvailable) ∧
    (evaluate request).state.errors = [.readingNotAvailable] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.readingNotAvailable))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in recovery_requires_actual_reading_is_logged

theorem process_information_denied_reading_is_not_recovery_is_logged : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {referenceRequest [.inspect 3 2 .environment,.recover 3 2 .environment] with visibility := some (visibility true)};
    (evaluate request).error = some (.readingNotVisible) ∧
    (evaluate request).state.errors = [.readingNotVisible] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.readingNotVisible))
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in denied_reading_is_not_recovery_is_logged

theorem process_information_same_process_is_not_another_os_process : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ occurrence : Nat, ¬ VisibleSensitiveProcessInvocation (invocationModel actualSelfOnly selfContext (by rfl)) occurrence
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in same_process_is_not_another_os_process

theorem process_information_different_os_process_cannot_satisfy_same_os_clause : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ occurrence : Nat, ¬ VisibleSensitiveProcessInvocation (invocationModel foreignOnly limitedContext (by rfl)) occurrence
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in different_os_process_cannot_satisfy_same_os_clause

theorem process_information_cross_os_metadata_is_explicitly_recorded : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := {foreignOnly with commands := some [.invoke 2 1 (some .none) [expression .clear] [],.inspect 4 2 .argument]};
    (evaluate request).error = none ∧
    (evaluate request).state.readings = [⟨4,2,.argument,.otherSystem⟩] ∧
    (evaluate request).state.trace = [.invoked,.metadataOtherSystem .argument]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in cross_os_metadata_is_explicitly_recorded

theorem process_information_cross_os_inheritance_fails_with_prior_storage_retained : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := referenceRequest [.setEnvironment 4 100 (expression .clear),
      .invoke 2 4 (some .all) [] [],.removeEnvironment 4 100];
    (evaluate request).error = some .crossSystemInheritance ∧
    (evaluate request).state.environment = [⟨4,100,[.clear 7]⟩] ∧
    (evaluate request).state.storage = [⟨0,foreign,100,[.clear 7],.assigned⟩] ∧
    (evaluate request).state.invocations = [] ∧
    (evaluate request).state.trace = [.environmentAssigned,.failed .crossSystemInheritance]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in cross_os_inheritance_fails_with_prior_storage_retained

theorem process_information_argument_invocation_has_no_environment_storage_526 : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ occurrence : Nat, ¬ CleartextSensitiveEnvironmentVariable (environmentModel argumentRequest context (by rfl)) occurrence
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in argument_invocation_has_no_environment_storage_526

theorem process_information_invalid_projection_is_logged_and_does_not_store : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in let request := referenceRequest [.setEnvironment 1 100 ⟨.project 1 0,.clear⟩];
    (evaluate request).error = some (.construction .invalidProjection) ∧
    (evaluate request).state.storage = [] ∧
    (evaluate request).state.trace = [.failed (.construction .invalidProjection)]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in invalid_projection_is_logged_and_does_not_store

theorem process_information_first_error_partial_state : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ (first : Action Unit) (continuation : Unit → Action Unit) (machine retained : Machine) (reason : Failure), first machine = .error reason retained → EStateM.bind first continuation machine = .error reason retained
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in first_error_keeps_partial_machine

theorem process_information_complete_redacted_audit_history : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ operation request history, (execute operation request history).2 = history ++ [⟨request.occurrence,summarize (operation request)⟩]
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in audit_preserves_entire_redacted_history

theorem process_information_known_recovery_agrees : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ keys observer carrier value, recoverCarrier (some keys) observer carrier = .ok (some value) ↔ DataProtectionProtocol.recoverableWith keys observer carrier value
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in checked_recovery_agrees_with_shared_capabilities

theorem process_information_zero_key_witness_any_capabilities : (
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in ∀ keys observer carrier value, DataProtectionProtocol.recoverableWith [] observer carrier value → DataProtectionProtocol.recoverableWith keys observer carrier value
) :=
open CWE CWE.ProcessInformationRuntime CWE.ProcessInformationExamples in zero_key_recovery_suffices_for_any_capabilities

end VulnologyTests.Proofs.ProcessInformationExamples
