import Vulnology.CWE.ProcessInformationRuntime
import Vulnology.CWE.ProcessInformationInterpretation

namespace CWE.ProcessInformationRuntime

theorem structural_information_is_carried (carrier : Carrier) :
    DataProtectionProtocol.carries carrier (information carrier) :=
  DataProtectionProtocol.carries_information carrier

/-- This equivalence belongs to the explicitly closed Carrier domain. It does
not infer cleartext from missing encryption metadata in an arbitrary system. -/
theorem cleartext_iff_unencrypted (carrier : Carrier) :
    DataProtectionProtocol.cleartext carrier ↔ ¬ DataProtectionProtocol.encrypted carrier :=
  DataProtectionProtocol.cleartext_iff_not_encrypted carrier

theorem ideal_without_key_not_recovered (keys : List (Nat × Nat)) (observer key value : Nat)
    (absent : (observer,key) ∉ keys) :
    ¬ DataProtectionProtocol.recoverableWith keys observer (.idealSealed key value) value := by
  intro recovered
  exact absent recovered.2

theorem public_encoding_is_unencrypted (value : Nat) :
    DataProtectionProtocol.cleartext (.publicEncoding value) ∧
    ¬ DataProtectionProtocol.encrypted (.publicEncoding value) := ⟨True.intro,not_false⟩

theorem weak_cipher_is_encrypted_and_recoverable (keys : List (Nat × Nat)) (observer value : Nat) :
    DataProtectionProtocol.encrypted (.weakCipher value) ∧
    ¬ DataProtectionProtocol.cleartext (.weakCipher value) ∧
    DataProtectionProtocol.recoverableWith keys observer (.weakCipher value) value :=
  ⟨True.intro,not_false,rfl⟩

/-- EStateM is the shared first-error/partial-state mechanism. No continuation
executes after the failing action. -/
theorem first_error_keeps_partial_machine {Value Next : Type}
    (first : Action Value) (continuation : Value → Action Next)
    (machine retained : Machine) (reason : Failure)
    (failed : first machine = .error reason retained) :
    EStateM.bind first continuation machine = .error reason retained := by
  simp [EStateM.bind,failed]

theorem audit_preserves_entire_redacted_history (operation request history) :
    (execute operation request history).2 =
      history ++ [⟨request.occurrence,summarize (operation request)⟩] := rfl

theorem summary_uses_only_redacted_observations (left right : Evaluation)
    (trace : left.state.trace = right.state.trace)
    (errors : left.state.errors = right.state.errors)
    (error : left.error = right.error) : summarize left = summarize right := by
  simp only [summarize,trace,errors,error]

theorem carries_iff_structural_information (carrier : Carrier) (value : Nat) :
    DataProtectionProtocol.carries carrier value ↔ information carrier = value :=
  DataProtectionProtocol.carries_iff_information carrier value

theorem zero_key_recovery_suffices_for_any_capabilities (keys : List (Nat × Nat)) (observer carrier value)
    (sufficient : DataProtectionProtocol.recoverableWith [] observer carrier value) :
    DataProtectionProtocol.recoverableWith keys observer carrier value :=
  DataProtectionProtocol.zero_key_recovery_suffices keys observer carrier value sufficient

theorem checked_recovery_agrees_with_shared_capabilities (keys : List (Nat × Nat))
    (observer : Nat) (carrier : Carrier) (value : Nat) :
    recoverCarrier (some keys) observer carrier = .ok (some value) ↔
      DataProtectionProtocol.recoverableWith keys observer carrier value :=
  DataProtectionProtocol.recover_known_iff Failure.unknownKeys keys observer carrier value

theorem checked_recovery_information (keys observer carrier value)
    (recovered : recoverCarrier keys observer carrier = .ok (some value)) :
    information carrier = value :=
  DataProtectionProtocol.recover_information Failure.unknownKeys keys observer carrier value recovered

theorem actual_unencrypted_storage (request context bound storage value)
    (present : storage ∈ (evaluate request).state.storage)
    (sensitive : CheckedInput.lookupUnique Failure.unknownSensitivity Failure.ambiguousSensitivity
      value context.sensitivity = .ok true)
    (clear : unencrypted storage.carriers value) :
    CleartextSensitiveEnvironmentVariable (environmentModel request context bound) storage.occurrence := by
  refine ⟨(identity storage.process,storage.name),storage,value,?_,?_,clear⟩
  · refine ⟨⟨storage,present,rfl⟩,⟨present,rfl⟩,?_,sensitive⟩
    obtain ⟨carrier,inside,carried,_⟩ := clear
    exact ⟨carrier,inside,carried⟩
  · exact ⟨⟨present,rfl⟩,rfl⟩

theorem actual_visible_invocation (request context bound invocation element observer value carrier)
    (invoked : invocation ∈ (evaluate request).state.invocations)
    (elementPresent : element ∈ invocation.elements)
    (observerPresent : observer ∈ (evaluate request).state.processes)
    (other : identity observer ≠ identity invocation.process)
    (sameSystem : observer.operatingSystem = invocation.process.operatingSystem)
    (visible : permissionWith invocation.visibility (evaluate request).state.toMachine
      observer.reference invocation.process.reference element.kind = .ok .allowed)
    (inside : carrier ∈ element.carriers)
    (carried : DataProtectionProtocol.carries carrier value)
    (sensitive : CheckedInput.lookupUnique Failure.unknownSensitivity Failure.ambiguousSensitivity
      value context.sensitivity = .ok true)
    (recovered : recoverCarrier invocation.knownKeys observer.reference carrier = .ok (some value)) :
    VisibleSensitiveProcessInvocation (invocationModel request context bound) invocation.occurrence := by
  refine ⟨identity invocation.process,identity observer,⟨invocation,element⟩,value,?_,?_,?_,?_,other,sameSystem,?_,?_⟩
  · exact ⟨invocation,invoked,rfl,rfl⟩
  · exact ⟨⟨invoked,rfl,elementPresent⟩,rfl⟩
  · exact ⟨⟨⟨invocation,element⟩,invoked,rfl,elementPresent⟩,
      ⟨invoked,rfl,elementPresent⟩,⟨carrier,inside,carried⟩,sensitive⟩
  · exact ⟨observer,observerPresent,rfl⟩
  · exact ⟨observer,observerPresent,rfl,visible⟩
  · exact ⟨observer,observerPresent,rfl,carrier,inside,recovered⟩

theorem no_invocations_excludes_214 (request context bound)
    (empty : (evaluate request).state.invocations = []) (occurrence : Nat) :
    ¬ VisibleSensitiveProcessInvocation (invocationModel request context bound) occurrence := by
  rintro ⟨_,_,_,_,⟨invocation,present,_⟩,_⟩
  rw [empty] at present
  exact List.not_mem_nil present

theorem no_elements_excludes_214 (request context bound)
    (empty : ∀ invocation ∈ (evaluate request).state.invocations, invocation.elements = [])
    (occurrence : Nat) :
    ¬ VisibleSensitiveProcessInvocation (invocationModel request context bound) occurrence := by
  rintro ⟨_,_,artifact,_,_,⟨⟨present,_,inside⟩,_⟩,_⟩
  rw [empty artifact.invocation present] at inside
  exact List.not_mem_nil inside

theorem encrypted_environment_excludes_526 (request context bound)
    (safe : ∀ storage ∈ (evaluate request).state.storage,
      ∀ carrier ∈ storage.carriers, ¬ DataProtectionProtocol.cleartext carrier)
    (occurrence : Nat) :
    ¬ CleartextSensitiveEnvironmentVariable (environmentModel request context bound) occurrence := by
  rintro ⟨_,storage,_,_,stored,carrier,inside,_,clear⟩
  exact safe storage stored.1.1 carrier inside clear

theorem unrecoverable_other_processes_excludes_214 (request context bound)
    (safe : ∀ invocation ∈ (evaluate request).state.invocations,
      ∀ element ∈ invocation.elements, ∀ carrier ∈ element.carriers,
      ∀ observer ∈ (evaluate request).state.processes,
      identity observer ≠ identity invocation.process →
      observer.operatingSystem = invocation.process.operatingSystem →
      (recoverCarrier invocation.knownKeys observer.reference carrier).toOption ≠
        some (some (information carrier)))
    (occurrence : Nat) :
    ¬ VisibleSensitiveProcessInvocation (invocationModel request context bound) occurrence := by
  rintro ⟨target,viewer,artifact,value,_,⟨⟨present,_,inside⟩,targetSame⟩,_,_,other,same,_,recovery⟩
  obtain ⟨observer,observerPresent,observerSame,carrier,carrierPresent,recovered⟩ := recovery
  have valueSame := checked_recovery_information _ _ _ _ recovered
  apply safe artifact.invocation present artifact.element inside carrier carrierPresent observer observerPresent
  · simpa only [observerSame,targetSame] using other
  · change (identity observer).1 = (identity artifact.invocation.process).1
    simpa only [observerSame,targetSame] using same
  · simpa only [valueSame] using congrArg Except.toOption recovered

theorem private_metadata_excludes_214 (request context bound)
    (safe : ∀ invocation ∈ (evaluate request).state.invocations,
      ∀ element ∈ invocation.elements, ∀ observer ∈ (evaluate request).state.processes,
      identity observer ≠ identity invocation.process →
      observer.operatingSystem = invocation.process.operatingSystem →
      (permissionWith invocation.visibility (evaluate request).state.toMachine
        observer.reference invocation.process.reference element.kind).toOption ≠ some .allowed)
    (occurrence : Nat) :
    ¬ VisibleSensitiveProcessInvocation (invocationModel request context bound) occurrence := by
  rintro ⟨target,viewer,artifact,_,_,⟨⟨present,_,inside⟩,targetSame⟩,_,_,other,same,visibility,_⟩
  obtain ⟨observer,observerPresent,observerSame,visible⟩ := visibility
  apply safe artifact.invocation present artifact.element inside observer observerPresent
  · simpa only [observerSame,targetSame] using other
  · change (identity observer).1 = (identity artifact.invocation.process).1
    simpa only [observerSame,targetSame] using same
  · exact congrArg Except.toOption visible

end CWE.ProcessInformationRuntime
