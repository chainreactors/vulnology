import Vulnology.Mod.RepresentationTransformation
import Vulnology.CWE.StorageMediumModel
import Vulnology.CWE.DataCarrierOperations
import Vulnology.CWE.CredentialAcquisitionProtocol
import Vulnology.CWE.ControlAuditRuntime
import Vulnology.CWE.PasswordEncoding
import Vulnology.CWE.StoredPasswordRecovery
import Vulnology.CWE.PasswordRepresentationBridges
import Vulnology.CWE.PasswordRepresentationProtocol

/-! Concrete finite positive and boundary examples use the thin protocol's
actual carrier/encoding/recovery operations. The declared plan families do not
claim global cryptographic adequacy or universal search infeasibility. -/
namespace CWE.PasswordRepresentationExamples

open DataProtectionProtocol PasswordRepresentationProtocol

abbrev storedRequest : Request := {
  occurrence := 31
  information := 42
  location := .stored 7
  sensitive := false
  critical := false
  credential := true
  productSphere := 1
  sphereAccess := []
  observable := [(9, .stored 7)]
  authorized := [(9, 42)]
  knownKeys := [(9, 50)]
  login := none
  sourceEndpoint := 0
  targetEndpoint := 0
  key := some 50
  sealAvailable := true
  authenticatedPeer := true
  tlsLabel := false }

theorem direct_available_recovery
    (choice : Representation) (request : Request) (isPassword : Bool)
    (keys : Option (List (Nat × Nat))) (budget actor resource : Nat)
    (password : isPassword = true) (location : request.location = .stored resource)
    (observed : (actor, request.location) ∈ request.observable) (feasible : 0 < budget)
    (produced : recoverCarrier RecoveryFailure.unknownKeys keys actor
      (represent choice request.information) = .ok (some request.information)) :
    (directModel choice request isPassword keys budget).RecoveryAt ()
      (represent choice request.information) resource actor () := by
  refine ⟨⟨rfl, password⟩, ?_, ⟨location, rfl, observed⟩, feasible, produced⟩
  refine ⟨trivial, trivial, ?_, represented_carries choice request.information⟩
  change some (represent choice request.information, request.location) =
    some (represent choice request.information, .stored resource)
  rw [location]

/-- Strong sealing is reversible to its authorized administrator in this
declared model. Neither plaintext nor a completed login/reuse is required. -/
theorem authorized_sealed_administrator_can_recover :
    RecoverablePasswordStorage
      (directModel (.idealSealed 50) storedRequest true (some [(9, 50)]) 1) () := by
  exact ⟨_, 7, 9, (), direct_available_recovery (.idealSealed 50) storedRequest true
    (some [(9, 50)]) 1 9 7 rfl rfl (by decide) (by decide)
      (sealed_known_capability RecoveryFailure.unknownKeys [(9, 50)] 9 50 42 (by decide))⟩

theorem administrator_recovery_is_not_unauthorized_credential_exposure :
    ¬ InsufficientlyProtectedCredentials
      (DataProtectionProtocol.credentials (representedOutput (.idealSealed 50)) storedRequest) () := by
  rintro ⟨_, carrier, location, actor, _, unauthorized, observed, _⟩
  have member : (actor, location) ∈ [(9, .stored 7)] := observed.1
  have sameActor : actor = 9 := congrArg Prod.fst (List.mem_singleton.mp member)
  subst actor
  apply unauthorized
  change (9, 42) ∈ ([(9, 42)] : List (Nat × Nat))
  decide

theorem plaintext_storage_can_be_recovered_without_a_key :
    RecoverablePasswordStorage (directModel .clear storedRequest true none 1) () := by
  exact ⟨_, 7, 9, (), direct_available_recovery .clear storedRequest true none 1 9 7
    rfl rfl (by decide) (by decide) rfl⟩

theorem known_missing_key_retains_known_absence :
    (directModel (.idealSealed 50) storedRequest true (some []) 1).produces () 9 () = .ok none :=
  sealed_missing_capability RecoveryFailure.unknownKeys [] 9 50 42 (by decide)

/-- This excludes only the explicitly declared direct-plan/key-capability
family; it is not a proof of cryptographic one-wayness or global safety. -/
theorem known_missing_key_excludes_this_direct_recovery_model :
    ¬ RecoverablePasswordStorage
      (directModel (.idealSealed 50) storedRequest true (some []) 1) () := by
  rintro ⟨carrier, resource, actor, plan, _, _, _, _, produced⟩
  change recoverCarrier RecoveryFailure.unknownKeys (some []) actor (.idealSealed 50 42) =
    .ok (some 42) at produced
  rw [sealed_missing_capability RecoveryFailure.unknownKeys [] actor 50 42 List.not_mem_nil] at produced
  cases produced

/-- Unknown required key metadata is an error, not a known empty password,
known absent recovery, or a safe/nonapplicable classification. -/
theorem unknown_keys_retains_error_distinct_from_known_absence :
    (directModel (.idealSealed 50) storedRequest true none 1).produces () 9 () =
      .error .unknownKeys ∧
    (directModel (.idealSealed 50) storedRequest true none 1).produces () 9 () ≠ .ok none := by
  have failed := sealed_unknown_keys RecoveryFailure.unknownKeys 9 50 42
  refine ⟨failed, ?_⟩
  change recoverCarrier RecoveryFailure.unknownKeys none 9 (.idealSealed 50 42) ≠ .ok none
  rw [failed]
  intro impossible
  cases impossible

theorem recovery_record_retains_original_result_and_arbitrary_history
    (occurrence : Nat) (result : Except RecoveryFailure (Option Nat))
    (history : List RecoveryAudit) :
    (recordRecovery occurrence result history).1 = result ∧
    (recordRecovery occurrence result history).2 =
      history ++ [⟨occurrence, summarizeRecovery result⟩] := by
  exact ⟨rfl, AuditedEvaluation.preserves_history summarizeRecovery occurrence result history⟩

theorem unknown_key_error_is_retained_in_redacted_audit (history : List RecoveryAudit) :
    (recordRecovery storedRequest.occurrence
      ((directModel (.idealSealed 50) storedRequest true none 1).produces () 9 ()) history).2 =
      history ++ [⟨31, .error .unknownKeys⟩] := rfl

theorem known_absent_recovery_has_a_distinct_redacted_audit (history : List RecoveryAudit) :
    (recordRecovery storedRequest.occurrence
      ((directModel (.idealSealed 50) storedRequest true (some []) 1).produces () 9 ()) history).2 =
      history ++ [⟨31, .absent⟩] := rfl

theorem nonpassword_stored_output_is_not_recoverable_password_storage :
    ¬ RecoverablePasswordStorage (directModel .clear storedRequest false none 1) () := by
  rintro ⟨_, _, _, _, password, _⟩
  exact Bool.noConfusion password.2

theorem transmitted_output_is_not_stored_password_recovery :
    ¬ RecoverablePasswordStorage (directModel .publicEncoding
      {storedRequest with location := .transmitted 8, observable := [(9, .transmitted 8)]}
      true none 1) () := by
  rintro ⟨carrier, resource, _, _, _, present, _⟩
  have artifact := present.2.2.1
  change some (.publicEncoding 42, (.transmitted 8 : Location)) =
    some (carrier, .stored resource) at artifact
  cases artifact

theorem another_resource_cannot_supply_the_stored_input :
    ¬ (directModel (.idealSealed 50) storedRequest true (some [(9, 50)]) 1).RecoveryAt
      () (.idealSealed 50 42) 8 9 () := by
  rintro ⟨_, _, available, _⟩
  have wrong : (DataLocation.stored 7 : Location) = .stored 8 := available.1
  cases wrong

abbrev dictionaryContext : CredentialAcquisitionProtocol.Context :=
  ⟨42, false, true, 2, [], [], [0, 42]⟩

abbrev dictionaryPlan : CredentialAcquisitionProtocol.Plan := ⟨.guess, 1⟩

theorem original_bounded_dictionary_produces_the_password :
    CredentialAcquisitionProtocol.run dictionaryContext dictionaryPlan = .obtained 42 := rfl

theorem feasible_dictionary_recovers_the_same_stored_password :
    RecoverablePasswordStorage
      (dictionaryModel (.idealSealed 50) storedRequest true dictionaryContext) () := by
  refine ⟨.idealSealed 50 42, 7, 9, dictionaryPlan, ⟨rfl, rfl⟩, ?_, ?_, ?_, rfl⟩
  · exact ⟨trivial, trivial, rfl, rfl⟩
  · exact ⟨⟨rfl, rfl, by decide⟩, rfl, 42, rfl⟩
  · change (1 : Nat) + 1 ≤ 2
    decide

theorem insufficient_dictionary_budget_retains_original_error :
    (dictionaryModel (.idealSealed 50) storedRequest true
      {dictionaryContext with budget := 1}).produces () 9 dictionaryPlan =
        .error (.acquisition .budgetExceeded) := rfl

theorem no_feasible_dictionary_plan_under_zero_budget :
    ¬ RecoverablePasswordStorage
      (dictionaryModel (.idealSealed 50) storedRequest true {dictionaryContext with budget := 0}) () := by
  rintro ⟨_, _, _, plan, _, _, _, feasible, _⟩
  exact Nat.not_succ_le_zero plan.index feasible

theorem unavailable_dictionary_input_retains_original_error :
    (dictionaryModel (.idealSealed 50) storedRequest true
      {dictionaryContext with dictionary := []}).produces () 9 dictionaryPlan =
        .error (.acquisition .unavailableInput) := rfl

theorem wrong_dictionary_candidate_is_not_the_same_password :
    (dictionaryModel (.idealSealed 50) storedRequest true dictionaryContext).produces
      () 9 ⟨.guess, 0⟩ = .ok (some 0) ∧
    ¬ (dictionaryModel (.idealSealed 50) storedRequest true dictionaryContext).RecoveryAt
      () (.idealSealed 50 42) 7 9 ⟨.guess, 0⟩ := by
  refine ⟨rfl, ?_⟩
  rintro ⟨_, _, _, _, produced⟩
  change (Except.ok (some 0) : Except RecoveryFailure (Option Nat)) = .ok (some 42) at produced
  cases produced

theorem dictionary_failure_preserves_original_redacted_history
    (history : List CredentialAcquisitionProtocol.Audit) :
    (CredentialAcquisitionProtocol.execute {dictionaryContext with budget := 1} dictionaryPlan history).2 =
      history ++ [⟨.guess, 1, 1, .error .budgetExceeded⟩] := rfl

theorem adapted_dictionary_error_retains_exact_reason_and_prior_audit
    (history : List RecoveryAudit) :
    (recordRecovery storedRequest.occurrence
      ((dictionaryModel (.idealSealed 50) storedRequest true
        {dictionaryContext with budget := 1}).produces () 9 dictionaryPlan) history).2 =
      history ++ [⟨31, .error (.acquisition .budgetExceeded)⟩] := rfl

abbrev publicEncodingRequest : EncodingRequest := ⟨42, .publicEncoding, true⟩
abbrev weakCipherRequest : EncodingRequest := ⟨42, .weakCipher, true⟩
abbrev strongEncodingRequest : EncodingRequest := ⟨42, .idealSealed 50, true⟩
abbrev plaintextWithoutEncoding : EncodingRequest := ⟨42, .clear, false⟩

theorem actual_public_encoding_is_weak : WeakPasswordEncoding (encodingModel publicEncodingRequest) () := by
  exact ⟨trivial, ⟨rfl, rfl, rfl⟩, rfl, rfl, Or.inl ⟨rfl, 42, rfl⟩⟩

theorem actual_weak_cipher_encoding_is_weak : WeakPasswordEncoding (encodingModel weakCipherRequest) () := by
  exact ⟨trivial, ⟨rfl, rfl, rfl⟩, rfl, rfl, Or.inr ⟨rfl, 42, rfl⟩⟩

theorem weak_cipher_stays_encrypted_and_not_cleartext :
    encrypted (encode 42 .weakCipher).1 ∧ ¬ cleartext (encode 42 .weakCipher).1 := by
  exact ⟨trivial, fun impossible => impossible⟩

theorem reversible_strong_encoding_is_not_weak :
    ¬ WeakPasswordEncoding (encodingModel strongEncodingRequest) () := by
  apply adequateActualEncoding_excludes_weakPasswordEncoding
  intro _ weak
  rcases weak with ⟨impossible, _⟩ | ⟨impossible, _⟩ <;> cases impossible

theorem plaintext_without_encoding_is_not_weak_encoding :
    ¬ WeakPasswordEncoding (encodingModel plaintextWithoutEncoding) () := by
  rintro ⟨_, applied, _, _, _⟩
  exact Bool.noConfusion applied.1

theorem unperformed_weak_encoding_is_not_an_actual_weak_password_encoding :
    ¬ WeakPasswordEncoding (encodingModel {publicEncodingRequest with performed := false}) () := by
  rintro ⟨_, applied, _, _, _⟩
  exact Bool.noConfusion applied.1

theorem a_decoder_is_not_an_actual_password_encoder :
    ¬ WeakPasswordEncoding
      {encodingModel publicEncodingRequest with coding :=
        {(encodingModel publicEncodingRequest).coding with direction := .decode}} () := by
  rintro ⟨_, _, direction, _⟩
  cases direction

theorem an_unrelated_scheme_cannot_supply_actual_encoding_weakness :
    ¬ WeakMechanism (.idealSealed 50) (.publicEncoding 42) := by
  rintro (⟨impossible, _⟩ | ⟨impossible, _⟩) <;> cases impossible

theorem encoding_a_nonpassword_is_not_weak_password_encoding :
    ¬ WeakPasswordEncoding (encodingModel {publicEncodingRequest with information := 7}) () := by
  rintro ⟨_, _, _, password, _⟩
  cases password

theorem weak_actual_encoding_needs_no_storage :
    WeakPasswordEncoding (encodingModel publicEncodingRequest) () ∧
    ¬ RecoverablePasswordStorage (directModel .publicEncoding
      {storedRequest with location := .transmitted 8, observable := [(9, .transmitted 8)]}
      true none 1) () :=
  ⟨actual_public_encoding_is_weak, transmitted_output_is_not_stored_password_recovery⟩

theorem stored_recoverability_does_not_imply_weak_encoding :
    RecoverablePasswordStorage
      (directModel (.idealSealed 50) storedRequest true (some [(9, 50)]) 1) () ∧
    ¬ WeakPasswordEncoding (encodingModel strongEncodingRequest) () :=
  ⟨authorized_sealed_administrator_can_recover, reversible_strong_encoding_is_not_weak⟩

theorem weak_encoding_with_the_same_stored_output_uses_the_conditional_bridge :
    RecoverablePasswordStorage (directModel .publicEncoding storedRequest true none 1) () := by
  apply weakEncoding_with_stored_output_and_feasible_recovery_implies_recoverableStorage
    (encoding := encodingModel publicEncodingRequest) (resource := 7) (actor := 9) (plan := ())
  · rfl
  · intro information password
    exact ⟨password, rfl⟩
  · exact ⟨trivial, trivial, rfl, rfl⟩
  · exact ⟨rfl, rfl, by decide⟩
  · change (0 : Nat) < 1
    decide
  · rfl
  · exact actual_public_encoding_is_weak

theorem recovered_password_with_explicit_unauthorized_observation_uses_the_522_bridge :
    InsufficientlyProtectedCredentials
      (DataProtectionProtocol.credentials (representedOutput .publicEncoding)
        {storedRequest with authorized := []}) () := by
  apply recoveredStoredPassword_with_same_unauthorized_observation_implies_insufficientCredentials
    (recovery := directModel .publicEncoding {storedRequest with authorized := []} true none 1)
    (carrier := .publicEncoding 42) (resource := 7) (actor := 9) (plan := ())
  · rfl
  · exact ⟨rfl, rfl⟩
  · exact List.not_mem_nil
  · exact ⟨by decide, rfl⟩
  · intro _
    rfl
  · exact direct_available_recovery .publicEncoding {storedRequest with authorized := []} true none 1 9 7
      rfl rfl (by decide) (by decide) rfl

end CWE.PasswordRepresentationExamples
