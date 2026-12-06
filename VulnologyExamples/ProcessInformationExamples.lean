import Vulnology.Mod.ProcessInformationProperties

namespace CWE.ProcessInformationExamples

open ProcessInformationRuntime

def parent : Process := ⟨1,0,10⟩
def target : Process := ⟨2,0,20⟩
def observer : Process := ⟨3,0,30⟩
def foreign : Process := ⟨4,1,10⟩
def processes : List Process := [parent,target,observer,foreign]
def values : List (Nat × Nat) := [(1,7),(2,8)]
def sensitivity : List (Nat × Bool) := [(0,false),(7,true),(8,true),(9,false)]

/-- This is an explicit finite host approval table for the declared process
identities and target slots. It is not a runtime default permission rule. -/
def visibility (restricted : Bool) : List (((Nat × Nat) × Kind) × Bool) :=
  processes.flatMap fun actual => ([1,2] : List Nat).flatMap fun process =>
    [Kind.argument,Kind.environment,Kind.other].map fun kind =>
      (((actual.reference,process),kind),!restricted || actual.reference == process)

def context : ProcessContext := ⟨values,sensitivity,some (visibility false),some [(2,50)]⟩
def referenceRequest (commands : List Command) : Request :=
  ⟨214,some processes,some [],some values,some sensitivity,
    some (visibility false),some [(2,50)],some commands⟩

def expression (representation : Representation) : Expression := ⟨.field 1,representation⟩
def secret : EnvironmentBinding := ⟨1,100,[.clear 7]⟩
def childSecret : EnvironmentBinding := ⟨2,100,[.clear 7]⟩
def initialSecret : Storage := ⟨0,parent,100,[.clear 7],.initial⟩
def assignedSecret : Storage := ⟨0,parent,100,[.clear 7],.assigned⟩
def inheritedSecret : Storage := ⟨1,target,100,[.clear 7],.inherited⟩

def envOnly : Request := { referenceRequest [.setEnvironment 1 100 (expression .clear)] with
  visibility := none, knownKeys := none }
def envOnlyContext : ProcessContext := {context with visibility := none,knownKeys := none}

def argumentRequest : Request := referenceRequest [.invoke 2 1 (some .none) [expression .clear] []]
def argument : Element := ⟨.argument,0,[.clear 7]⟩
def argumentInvocation : Invocation := ⟨0,target,[argument],visibility false,some [(2,50)]⟩
def otherRequest : Request := referenceRequest [.invoke 2 1 (some .none) [] [expression .clear]]
def otherElement : Element := ⟨.other,0,[.clear 7]⟩
def otherInvocation : Invocation := ⟨0,target,[otherElement],visibility false,some [(2,50)]⟩

def inheritedRequest : Request := { referenceRequest [.invoke 2 1 (some .all) [] []] with
  environment := some [secret] }
def envElement : Element := ⟨.environment,100,[.clear 7]⟩
def envInvocation : Invocation := ⟨2,target,[envElement],visibility false,some [(2,50)]⟩

def protectedContext : ProcessContext := {context with visibility := some (visibility true)}
def protectedRequest : Request := { inheritedRequest with visibility := some (visibility true) }

def representedRequest (representation : Representation) : Request := referenceRequest
  [.setEnvironment 1 100 (expression representation),.invoke 2 1 (some .all) [] []]
def representedElement (carrier : Carrier) : Element := ⟨.environment,100,[carrier]⟩
def representedInvocation (carrier : Carrier) (keys : List (Nat × Nat) := [(2,50)]) : Invocation :=
  ⟨2,target,[representedElement carrier],visibility false,some keys⟩

def idealRequest : Request := representedRequest (.idealSealed 50)
def weakRequest : Request := representedRequest .weakCipher
def encodedRequest : Request := representedRequest .publicEncoding

theorem env_only_has_real_storage_without_invocation_or_metadata_evidence :
    (evaluate envOnly).error = none ∧ (evaluate envOnly).context = some envOnlyContext ∧
    (evaluate envOnly).state.environment = [secret] ∧
    (evaluate envOnly).state.storage = [assignedSecret] ∧
    (evaluate envOnly).state.invocations = [] ∧ (evaluate envOnly).state.trace = [.environmentAssigned] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem env_only_526 :
    CleartextSensitiveEnvironmentVariable (environmentModel envOnly envOnlyContext (by rfl)) 0 := by
  apply actual_unencrypted_storage envOnly envOnlyContext (by rfl) assignedSecret 7
  · change assignedSecret ∈ [assignedSecret]; simp
  · rfl
  · exact ⟨.clear 7,by simp [assignedSecret],rfl,True.intro⟩

theorem env_only_no_214 (occurrence : Nat) :
    ¬ VisibleSensitiveProcessInvocation (invocationModel envOnly envOnlyContext (by rfl)) occurrence :=
  no_invocations_excludes_214 envOnly envOnlyContext (by rfl) rfl occurrence

theorem actual_argument_invocation_without_read :
    (evaluate argumentRequest).error = none ∧
    (evaluate argumentRequest).state.invocations = [argumentInvocation] ∧
    (evaluate argumentRequest).state.readings = [] ∧ (evaluate argumentRequest).state.storage = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem actual_argument_214 :
    VisibleSensitiveProcessInvocation (invocationModel argumentRequest context (by rfl)) 0 := by
  apply actual_visible_invocation argumentRequest context (by rfl) argumentInvocation argument observer 7 (.clear 7)
  · change argumentInvocation ∈ [argumentInvocation]; simp
  · simp [argumentInvocation]
  · change observer ∈ processes; simp [processes]
  · decide
  · rfl
  · rfl
  · simp [argument]
  · rfl
  · rfl
  · rfl

theorem actual_other_element_214 :
    VisibleSensitiveProcessInvocation (invocationModel otherRequest context (by rfl)) 0 := by
  apply actual_visible_invocation otherRequest context (by rfl) otherInvocation otherElement observer 7 (.clear 7)
  · change otherInvocation ∈ [otherInvocation]; simp
  · simp [otherInvocation]
  · change observer ∈ processes; simp [processes]
  · decide
  · rfl
  · rfl
  · simp [otherElement]
  · rfl
  · rfl
  · rfl

theorem actual_environment_inheritance_and_read :
    let request := {inheritedRequest with commands := some [.invoke 2 1 (some .all) [] [],.inspect 3 2 .environment,.recover 3 2 .environment]}
    (evaluate request).error = none ∧
    (evaluate request).state.environment = [secret,childSecret] ∧
    (evaluate request).state.storage = [initialSecret,inheritedSecret] ∧
    (evaluate request).state.invocations = [envInvocation] ∧ readValues (evaluate request) = [7] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_inherited_env_214_without_read :
    VisibleSensitiveProcessInvocation (invocationModel inheritedRequest context (by rfl)) 2 := by
  apply actual_visible_invocation inheritedRequest context (by rfl) envInvocation envElement observer 7 (.clear 7)
  · change envInvocation ∈ [envInvocation]; simp
  · simp [envInvocation]
  · change observer ∈ processes; simp [processes]
  · decide
  · rfl
  · rfl
  · simp [envElement]
  · rfl
  · rfl
  · rfl

theorem initial_environment_without_new_assignment_is_526 :
    CleartextSensitiveEnvironmentVariable (environmentModel inheritedRequest context (by rfl)) 0 := by
  apply actual_unencrypted_storage inheritedRequest context (by rfl) initialSecret 7
  · change initialSecret ∈ [initialSecret,inheritedSecret]; simp
  · rfl
  · exact ⟨.clear 7,by simp [initialSecret],rfl,True.intro⟩

theorem inherited_environment_is_actual_storage_526 :
    CleartextSensitiveEnvironmentVariable (environmentModel inheritedRequest context (by rfl)) 1 := by
  apply actual_unencrypted_storage inheritedRequest context (by rfl) inheritedSecret 7
  · change inheritedSecret ∈ [initialSecret,inheritedSecret]; simp
  · rfl
  · exact ⟨.clear 7,by simp [inheritedSecret],rfl,True.intro⟩

theorem protected_metadata_does_not_hide_actual_526 :
    CleartextSensitiveEnvironmentVariable (environmentModel protectedRequest protectedContext (by rfl)) 1 := by
  apply actual_unencrypted_storage protectedRequest protectedContext (by rfl) inheritedSecret 7
  · change inheritedSecret ∈ [initialSecret,inheritedSecret]; simp
  · rfl
  · exact ⟨.clear 7,by simp [inheritedSecret],rfl,True.intro⟩

theorem protected_metadata_excludes_214 (occurrence : Nat) :
    ¬ VisibleSensitiveProcessInvocation (invocationModel protectedRequest protectedContext (by rfl)) occurrence := by
  apply private_metadata_excludes_214
  decide

theorem ideal_encryption_still_exposes_ciphertext_but_not_plain_information :
    let request := { idealRequest with
      commands := some [.setEnvironment 1 100 (expression (.idealSealed 50)),.invoke 2 1 (some .all) [] [],.inspect 3 2 .environment]}
    (evaluate request).error = none ∧ readValues (evaluate request) = [] ∧
    (evaluate request).state.readings = [⟨3,2,.environment,.visible [representedElement (.idealSealed 50 7)]⟩] ∧
    (evaluate request).state.trace = [.environmentAssigned,.environmentInherited,.invoked,.metadataVisible .environment] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem ideal_protection_preserves_legitimate_owner_read :
    let request := { idealRequest with
      commands := some [.setEnvironment 1 100 (expression (.idealSealed 50)),.invoke 2 1 (some .all) [] [],.inspect 2 2 .environment,.recover 2 2 .environment]}
    (evaluate request).error = none ∧ readValues (evaluate request) = [7] := ⟨rfl,rfl⟩

theorem ideal_metadata_has_no_214 (occurrence : Nat) :
    ¬ VisibleSensitiveProcessInvocation (invocationModel idealRequest context (by rfl)) occurrence := by
  apply unrecoverable_other_processes_excludes_214
  decide

theorem ideal_environment_has_no_526 (occurrence : Nat) :
    ¬ CleartextSensitiveEnvironmentVariable (environmentModel idealRequest context (by rfl)) occurrence := by
  apply encrypted_environment_excludes_526
  decide

theorem weak_encryption_is_not_526 (occurrence : Nat) :
    ¬ CleartextSensitiveEnvironmentVariable (environmentModel weakRequest context (by rfl)) occurrence := by
  apply encrypted_environment_excludes_526
  decide

def unknownKeyContext : ProcessContext := {context with knownKeys := none}
def rawUnknownKeys : Request := {argumentRequest with knownKeys := none}
def rawUnknownInvocation : Invocation := {argumentInvocation with knownKeys := none}
def leakedContext : ProcessContext := {context with knownKeys := some [(2,50),(3,50)]}
def leakedIdeal : Request := {idealRequest with knownKeys := some [(2,50),(3,50)]}
def unknownProtectedContext : ProcessContext := {protectedContext with knownKeys := none}
def unknownProtectedIdeal : Request := {idealRequest with visibility := some (visibility true),knownKeys := none}
def partialReading : Request := {unknownProtectedIdeal with commands := some [.setEnvironment 1 100 (expression (.idealSealed 50)),.invoke 2 1 (some .all) [] [],
   .inspect 2 2 .environment,.recover 2 2 .environment,.setEnvironment 1 101 (expression .clear)]}
def initialClearRead : Request := {inheritedRequest with knownKeys := none,commands := some [.inspect 3 1 .environment,.recover 3 1 .environment]}
def emptyInvocation : Request := {referenceRequest [.invoke 2 999 (some .none) [] []] with
  visibility := none,knownKeys := none}
def emptyContext : ProcessContext := {context with visibility := none,knownKeys := none}
def unsetRequest : Request := referenceRequest
  [.setEnvironment 1 100 (expression .clear),.removeEnvironment 1 100,.invoke 2 1 (some .all) [] []]
def selectedRequest : Request := {inheritedRequest with environment := some [secret,⟨1,101,[.clear 9]⟩], commands := some [.invoke 2 1 (some (.selected [100])) [] []]}

theorem empty_invocation_avoids_unrelated_parent_visibility_and_keys :
    (evaluate emptyInvocation).error = none ∧
    (evaluate emptyInvocation).state.invocations = [⟨0,target,[],[],none⟩] ∧
    (evaluate emptyInvocation).state.trace = [.invoked] := ⟨rfl,rfl,rfl⟩

theorem empty_invocation_has_no_214 (occurrence : Nat) :
    ¬ VisibleSensitiveProcessInvocation (invocationModel emptyInvocation emptyContext (by rfl)) occurrence := by
  apply no_elements_excludes_214
  intro invocation present
  change invocation ∈ [⟨0,target,[],[],none⟩] at present
  simp only [List.mem_singleton] at present
  subst invocation
  rfl

theorem unknown_key_table_does_not_block_cleartext :
    (evaluate rawUnknownKeys).error = none ∧
    (evaluate rawUnknownKeys).state.invocations = [rawUnknownInvocation] := ⟨rfl,rfl⟩

theorem unknown_keys_preserve_actual_ciphertext_reading_and_prior_effects :
    (evaluate partialReading).error = some .unknownKeys ∧
    (evaluate partialReading).state.readings = [⟨2,2,.environment,.visible [representedElement (.idealSealed 50 7)]⟩] ∧
    (evaluate partialReading).state.recoveries = [] ∧
    (evaluate partialReading).state.storage.length = 2 ∧
    (evaluate partialReading).state.environment.length = 2 ∧
    (evaluate partialReading).state.errors = [.unknownKeys] ∧
    (evaluate partialReading).state.trace = [.environmentAssigned,.environmentInherited,.invoked,
      .metadataVisible .environment,.failed .unknownKeys] := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem known_empty_keys_are_distinct_from_unknown :
    (evaluate {idealRequest with knownKeys := some []}).error = none ∧
    (evaluate {idealRequest with knownKeys := none}).error = some .unknownKeys ∧
    (evaluate {idealRequest with knownKeys := none}).state.storage.length = 1 ∧
    (evaluate {idealRequest with knownKeys := none}).state.invocations = [] := ⟨rfl,rfl,rfl,rfl⟩

theorem env_only_reads_are_not_invocations :
    (evaluate initialClearRead).error = none ∧ readValues (evaluate initialClearRead) = [7] ∧
    (evaluate initialClearRead).state.invocations = [] := ⟨rfl,rfl,rfl⟩

theorem selected_inheritance_copies_only_actual_selected_binding :
    (evaluate selectedRequest).error = none ∧
    (evaluate selectedRequest).state.environment = [secret,⟨1,101,[.clear 9]⟩,childSecret] ∧
    ((evaluate selectedRequest).state.invocations.map Invocation.elements) = [[envElement]] := ⟨rfl,rfl,rfl⟩

theorem remove_does_not_erase_prior_storage_history :
    (evaluate unsetRequest).error = none ∧ (evaluate unsetRequest).state.environment = [] ∧
    (evaluate unsetRequest).state.storage = [assignedSecret] ∧
    ((evaluate unsetRequest).state.invocations.map Invocation.elements) = [[]] := ⟨rfl,rfl,rfl,rfl⟩

theorem removed_environment_still_has_historical_526 :
    CleartextSensitiveEnvironmentVariable (environmentModel unsetRequest context (by rfl)) 0 := by
  apply actual_unencrypted_storage unsetRequest context (by rfl) assignedSecret 7
  · change assignedSecret ∈ [assignedSecret]; simp
  · rfl
  · exact ⟨.clear 7,by simp [assignedSecret],rfl,True.intro⟩

theorem no_inheritance_does_not_create_214_from_parent_environment :
    let request := {inheritedRequest with commands := some [.invoke 2 1 (some .none) [] []]}
    (evaluate request).error = none ∧ (evaluate request).state.environment = [secret] ∧
    ((evaluate request).state.invocations.map Invocation.elements) = [[]] := ⟨rfl,rfl,rfl⟩

theorem public_encoding_is_actual_unencrypted_environment_526 :
    CleartextSensitiveEnvironmentVariable (environmentModel encodedRequest context (by rfl)) 0 := by
  apply actual_unencrypted_storage encodedRequest context (by rfl) ⟨0,parent,100,[.publicEncoding 7],.assigned⟩ 7
  · change (⟨0,parent,100,[.publicEncoding 7],.assigned⟩ : Storage) ∈ [⟨0,parent,100,[.publicEncoding 7],.assigned⟩,⟨1,target,100,[.publicEncoding 7],.inherited⟩]; simp
  · rfl
  · exact ⟨.publicEncoding 7,by simp,rfl,True.intro⟩

theorem unknown_keys_cleartext_is_214 :
    VisibleSensitiveProcessInvocation (invocationModel rawUnknownKeys unknownKeyContext (by rfl)) 0 := by
  apply actual_visible_invocation rawUnknownKeys unknownKeyContext (by rfl) (rawUnknownInvocation) (argument) observer 7 (.clear 7)
  · change (rawUnknownInvocation) ∈ [(rawUnknownInvocation)]; simp
  · simp [rawUnknownInvocation,argumentInvocation]
  · change observer ∈ processes; simp [processes]
  · decide
  · rfl
  · rfl
  · simp [argument]
  · rfl
  · rfl
  · rfl

theorem public_encoding_is_214 :
    VisibleSensitiveProcessInvocation (invocationModel encodedRequest context (by rfl)) 2 := by
  apply actual_visible_invocation encodedRequest context (by rfl) (representedInvocation (.publicEncoding 7)) (representedElement (.publicEncoding 7)) observer 7 (.publicEncoding 7)
  · change (representedInvocation (.publicEncoding 7)) ∈ [(representedInvocation (.publicEncoding 7))]; simp
  · simp [representedInvocation]
  · change observer ∈ processes; simp [processes]
  · decide
  · rfl
  · rfl
  · simp [representedElement]
  · rfl
  · rfl
  · rfl

theorem weak_cipher_is_214 :
    VisibleSensitiveProcessInvocation (invocationModel weakRequest context (by rfl)) 2 := by
  apply actual_visible_invocation weakRequest context (by rfl) (representedInvocation (.weakCipher 7)) (representedElement (.weakCipher 7)) observer 7 (.weakCipher 7)
  · change (representedInvocation (.weakCipher 7)) ∈ [(representedInvocation (.weakCipher 7))]; simp
  · simp [representedInvocation]
  · change observer ∈ processes; simp [processes]
  · decide
  · rfl
  · rfl
  · simp [representedElement]
  · rfl
  · rfl
  · rfl

theorem leaked_key_is_214 :
    VisibleSensitiveProcessInvocation (invocationModel leakedIdeal leakedContext (by rfl)) 2 := by
  apply actual_visible_invocation leakedIdeal leakedContext (by rfl) (representedInvocation (.idealSealed 50 7) [(2,50),(3,50)]) (representedElement (.idealSealed 50 7)) observer 7 (.idealSealed 50 7)
  · change (representedInvocation (.idealSealed 50 7) [(2,50),(3,50)]) ∈ [(representedInvocation (.idealSealed 50 7) [(2,50),(3,50)])]; simp
  · simp [representedInvocation]
  · change observer ∈ processes; simp [processes]
  · decide
  · rfl
  · rfl
  · simp [representedElement]
  · rfl
  · rfl
  · rfl

theorem leaked_key_does_not_make_encryption_cleartext (occurrence : Nat) :
    ¬ CleartextSensitiveEnvironmentVariable (environmentModel leakedIdeal leakedContext (by rfl)) occurrence := by
  apply encrypted_environment_excludes_526
  decide

theorem first_error_records_complete_prior_history :
    let request := referenceRequest [.setEnvironment 1 100 (expression .clear),
      .inspect 3 1 .environment,.recover 3 1 .environment,.removeEnvironment 1 101,
      .removeEnvironment 1 100]
    (evaluate request).error = some .environmentNotFound ∧
    (evaluate request).state.environment = [secret] ∧ readValues (evaluate request) = [7] ∧
    (evaluate request).state.trace = [.environmentAssigned,.metadataVisible .environment,
      .recovered .environment,.failed .environmentNotFound] := ⟨rfl,rfl,rfl,rfl⟩

theorem audit_redacts_distinct_sensitive_payloads_but_keeps_private_results :
    let left := referenceRequest [.setEnvironment 1 100 (expression .clear)]
    let right := {left with values := some [(1,8),(2,8)]}
    summarize (evaluate left) = summarize (evaluate right) ∧
    (evaluate left).state.environment ≠ (evaluate right).state.environment ∧
    (execute evaluate left [⟨1,summarize (evaluate right)⟩]).2 =
      [⟨1,summarize (evaluate right)⟩,⟨214,summarize (evaluate left)⟩] := by
  exact ⟨rfl,by decide,rfl⟩

theorem unknown_processes_is_logged :
    let request := {envOnly with processes := none}
    (evaluate request).error = some (.unknownProcesses) ∧
    (evaluate request).state.errors = [.unknownProcesses] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownProcesses)) := ⟨rfl,rfl,rfl⟩

theorem unknown_environment_is_logged :
    let request := {envOnly with environment := none}
    (evaluate request).error = some (.unknownEnvironment) ∧
    (evaluate request).state.errors = [.unknownEnvironment] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownEnvironment)) := ⟨rfl,rfl,rfl⟩

theorem unknown_commands_is_logged :
    let request := {envOnly with commands := none}
    (evaluate request).error = some (.unknownCommands) ∧
    (evaluate request).state.errors = [.unknownCommands] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownCommands)) := ⟨rfl,rfl,rfl⟩

theorem unknown_values_is_logged :
    let request := {envOnly with values := none}
    (evaluate request).error = some (.unknownValues) ∧
    (evaluate request).state.errors = [.unknownValues] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownValues)) := ⟨rfl,rfl,rfl⟩

theorem unknown_sensitivity_is_logged :
    let request := {envOnly with sensitivity := none}
    (evaluate request).error = some (.unknownSensitivity) ∧
    (evaluate request).state.errors = [.unknownSensitivity] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownSensitivity)) := ⟨rfl,rfl,rfl⟩

theorem duplicate_reference_is_logged :
    let request := {envOnly with processes := some [parent,parent]}
    (evaluate request).error = some (.duplicateProcessReference) ∧
    (evaluate request).state.errors = [.duplicateProcessReference] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.duplicateProcessReference)) := ⟨rfl,rfl,rfl⟩

theorem duplicate_os_pid_is_logged :
    let request := {envOnly with processes := some [parent,{parent with reference := 9}]}
    (evaluate request).error = some (.duplicateOSPid) ∧
    (evaluate request).state.errors = [.duplicateOSPid] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.duplicateOSPid)) := ⟨rfl,rfl,rfl⟩

theorem duplicate_environment_is_logged :
    let request := {envOnly with environment := some [secret,secret]}
    (evaluate request).error = some (.duplicateEnvironmentBinding) ∧
    (evaluate request).state.errors = [.duplicateEnvironmentBinding] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.duplicateEnvironmentBinding)) := ⟨rfl,rfl,rfl⟩

theorem duplicate_values_is_logged :
    let request := {envOnly with values := some [(1,7),(1,8)]}
    (evaluate request).error = some (.construction .ambiguousInformation) ∧
    (evaluate request).state.errors = [.construction .ambiguousInformation] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.construction .ambiguousInformation)) := ⟨rfl,rfl,rfl⟩

theorem duplicate_sensitivity_is_logged :
    let request := {envOnly with sensitivity := some [(7,true),(7,false)]}
    (evaluate request).error = some (.ambiguousSensitivity) ∧
    (evaluate request).state.errors = [.ambiguousSensitivity] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.ambiguousSensitivity)) := ⟨rfl,rfl,rfl⟩

theorem duplicate_visibility_is_logged :
    let request := {envOnly with visibility := some [(((1,2),.argument),true),(((1,2),.argument),false)]}
    (evaluate request).error = some (.ambiguousVisibility) ∧
    (evaluate request).state.errors = [.ambiguousVisibility] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.ambiguousVisibility)) := ⟨rfl,rfl,rfl⟩

theorem duplicate_keys_is_logged :
    let request := {envOnly with knownKeys := some [(2,50),(2,50)]}
    (evaluate request).error = some (.duplicateKeyCapability) ∧
    (evaluate request).state.errors = [.duplicateKeyCapability] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.duplicateKeyCapability)) := ⟨rfl,rfl,rfl⟩

theorem unknown_metadata_process_is_logged :
    let request := {envOnly with visibility := some [(((99,2),.argument),true)]}
    (evaluate request).error = some (.unknownMetadataProcess) ∧
    (evaluate request).state.errors = [.unknownMetadataProcess] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownMetadataProcess)) := ⟨rfl,rfl,rfl⟩

theorem unknown_capability_process_is_logged :
    let request := {envOnly with knownKeys := some [(99,50)]}
    (evaluate request).error = some (.unknownCapabilityProcess) ∧
    (evaluate request).state.errors = [.unknownCapabilityProcess] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownCapabilityProcess)) := ⟨rfl,rfl,rfl⟩

theorem unknown_actual_classification_is_logged :
    let request := {envOnly with sensitivity := some [(0,false)]}
    (evaluate request).error = some (.unknownSensitivity) ∧
    (evaluate request).state.errors = [.unknownSensitivity] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownSensitivity)) := ⟨rfl,rfl,rfl⟩

theorem unknown_needed_visibility_is_logged :
    let request := {argumentRequest with visibility := none}
    (evaluate request).error = some (.unknownVisibility) ∧
    (evaluate request).state.errors = [.unknownVisibility] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownVisibility)) := ⟨rfl,rfl,rfl⟩

theorem unknown_inheritance_is_logged :
    let request := referenceRequest [.invoke 2 1 none [] []]
    (evaluate request).error = some (.unknownInheritance) ∧
    (evaluate request).state.errors = [.unknownInheritance] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.unknownInheritance)) := ⟨rfl,rfl,rfl⟩

theorem duplicate_inheritance_is_logged :
    let request := {inheritedRequest with commands := some [.invoke 2 1 (some (.selected [100,100])) [] []]}
    (evaluate request).error = some (.duplicateInheritance) ∧
    (evaluate request).state.errors = [.duplicateInheritance] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.duplicateInheritance)) := ⟨rfl,rfl,rfl⟩

theorem missing_selected_binding_is_logged :
    let request := {inheritedRequest with commands := some [.invoke 2 1 (some (.selected [101])) [] []]}
    (evaluate request).error = some (.environmentNotFound) ∧
    (evaluate request).state.errors = [.environmentNotFound] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.environmentNotFound)) := ⟨rfl,rfl,rfl⟩

theorem missing_parent_when_inherited_is_logged :
    let request := referenceRequest [.invoke 2 999 (some .all) [] []]
    (evaluate request).error = some (.processNotFound) ∧
    (evaluate request).state.errors = [.processNotFound] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.processNotFound)) := ⟨rfl,rfl,rfl⟩

theorem missing_actual_process_is_logged :
    let request := referenceRequest [.setEnvironment 99 100 (expression .clear)]
    (evaluate request).error = some (.processNotFound) ∧
    (evaluate request).state.errors = [.processNotFound] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.processNotFound)) := ⟨rfl,rfl,rfl⟩

theorem recovery_requires_actual_reading_is_logged :
    let request := referenceRequest [.recover 3 2 .environment]
    (evaluate request).error = some (.readingNotAvailable) ∧
    (evaluate request).state.errors = [.readingNotAvailable] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.readingNotAvailable)) := ⟨rfl,rfl,rfl⟩

theorem denied_reading_is_not_recovery_is_logged :
    let request := {referenceRequest [.inspect 3 2 .environment,.recover 3 2 .environment] with visibility := some (visibility true)}
    (evaluate request).error = some (.readingNotVisible) ∧
    (evaluate request).state.errors = [.readingNotVisible] ∧
    ((evaluate request).state.trace.getLast?) = some (.failed (.readingNotVisible)) := ⟨rfl,rfl,rfl⟩

def limitedVisibility : List (((Nat × Nat) × Kind) × Bool) :=
  ([2,4] : List Nat).flatMap fun observer =>
    [Kind.argument,Kind.environment,Kind.other].map fun kind => (((observer,2),kind),true)
def limitedContext : ProcessContext := {context with visibility := some limitedVisibility,knownKeys := none}
def selfOnly : Request := {argumentRequest with processes := some [target], visibility := some limitedVisibility,knownKeys := none}
def foreignOnly : Request := {selfOnly with processes := some [target,foreign]}

-- The explicit visibility table must mention only actual process identities.
def selfVisibility : List (((Nat × Nat) × Kind) × Bool) :=
  [Kind.argument,Kind.environment,Kind.other].map fun kind => (((2,2),kind),true)
def selfContext : ProcessContext := {context with visibility := some selfVisibility,knownKeys := none}
def actualSelfOnly : Request := {selfOnly with visibility := some selfVisibility}

theorem same_process_is_not_another_os_process (occurrence : Nat) :
    ¬ VisibleSensitiveProcessInvocation (invocationModel actualSelfOnly selfContext (by rfl)) occurrence := by
  apply private_metadata_excludes_214
  decide

theorem different_os_process_cannot_satisfy_same_os_clause (occurrence : Nat) :
    ¬ VisibleSensitiveProcessInvocation (invocationModel foreignOnly limitedContext (by rfl)) occurrence := by
  apply private_metadata_excludes_214
  decide

theorem cross_os_metadata_is_explicitly_recorded :
    let request := {foreignOnly with commands := some [.invoke 2 1 (some .none) [expression .clear] [],.inspect 4 2 .argument]}
    (evaluate request).error = none ∧
    (evaluate request).state.readings = [⟨4,2,.argument,.otherSystem⟩] ∧
    (evaluate request).state.trace = [.invoked,.metadataOtherSystem .argument] := ⟨rfl,rfl,rfl⟩

theorem cross_os_inheritance_fails_with_prior_storage_retained :
    let request := referenceRequest [.setEnvironment 4 100 (expression .clear),
      .invoke 2 4 (some .all) [] [],.removeEnvironment 4 100]
    (evaluate request).error = some .crossSystemInheritance ∧
    (evaluate request).state.environment = [⟨4,100,[.clear 7]⟩] ∧
    (evaluate request).state.storage = [⟨0,foreign,100,[.clear 7],.assigned⟩] ∧
    (evaluate request).state.invocations = [] ∧
    (evaluate request).state.trace = [.environmentAssigned,.failed .crossSystemInheritance] := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem argument_invocation_has_no_environment_storage_526 (occurrence : Nat) :
    ¬ CleartextSensitiveEnvironmentVariable (environmentModel argumentRequest context (by rfl)) occurrence := by
  apply encrypted_environment_excludes_526
  decide

theorem invalid_projection_is_logged_and_does_not_store :
    let request := referenceRequest [.setEnvironment 1 100 ⟨.project 1 0,.clear⟩]
    (evaluate request).error = some (.construction .invalidProjection) ∧
    (evaluate request).state.storage = [] ∧
    (evaluate request).state.trace = [.failed (.construction .invalidProjection)] := ⟨rfl,rfl,rfl⟩

end CWE.ProcessInformationExamples
