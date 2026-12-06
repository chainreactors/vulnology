import Vulnology.CWE.PasswordEncoding
import Vulnology.CWE.StoredPasswordRecovery

/-! Conditional bridges over the same actual occurrence, carrier and password.
Taxonomy supplies neither stored output, a feasible plan, actor access nor an
unauthorized credential interpretation. No configuration role is required. -/
namespace CWE

theorem weakEncoding_with_stored_output_and_feasible_recovery_implies_recoverableStorage
    {encoding : PasswordEncoding Occurrence Information Carrier Scheme Meaning}
    {recovery : StoredPasswordRecovery Occurrence Information Carrier Resource Channel Actor Plan Failure}
    {occurrence resource actor plan}
    (sameInformation : recovery.passwords.handling.information occurrence =
      encoding.coding.representation.transformation.input occurrence)
    (samePassword : ∀ information, encoding.password information → recovery.passwords.password information)
    (stored : recovery.passwords.handling.Present occurrence
      (encoding.coding.representation.transformation.output occurrence).1 (.stored resource))
    (available : recovery.availableInput occurrence actor
      (encoding.coding.representation.transformation.output occurrence).1 resource plan)
    (feasible : recovery.feasible occurrence actor plan)
    (produced : recovery.produces occurrence actor plan =
      .ok (some (encoding.coding.representation.transformation.input occurrence)))
    (weak : WeakPasswordEncoding encoding occurrence) :
    RecoverablePasswordStorage recovery occurrence := by
  obtain ⟨_, _, _, password, _⟩ := weak
  refine ⟨_, resource, actor, plan, ?_, stored, available, feasible, ?_⟩
  · rw [sameInformation]
    exact samePassword _ password
  · simpa only [sameInformation] using produced

theorem recoveredStoredPassword_with_same_unauthorized_observation_implies_insufficientCredentials
    {recovery : StoredPasswordRecovery Occurrence Information Carrier Resource Channel Actor Plan Failure}
    {credentials : CredentialProtection Occurrence Information Carrier Resource Channel Actor}
    {occurrence carrier resource actor plan}
    (sameHandling : credentials.disclosure.handling = recovery.passwords.handling)
    (credential : credentials.authenticationCredential (recovery.passwords.handling.information occurrence))
    (unauthorized : ¬ credentials.disclosure.authorized actor
      (recovery.passwords.handling.information occurrence))
    (observed : credentials.disclosure.canObserve actor (.stored resource) carrier)
    (interpretsRecovery : recovery.produces occurrence actor plan =
      .ok (some (recovery.passwords.handling.information occurrence)) →
      credentials.disclosure.canRecover actor carrier (recovery.passwords.handling.information occurrence))
    (recovered : recovery.RecoveryAt occurrence carrier resource actor plan) :
    InsufficientlyProtectedCredentials credentials occurrence := by
  obtain ⟨_, present, _, _, produced⟩ := recovered
  rw [InsufficientlyProtectedCredentials, sameHandling]
  exact ⟨credential, carrier, .stored resource, actor, present,
    unauthorized, observed, interpretsRecovery produced⟩

end CWE
