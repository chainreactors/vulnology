import Vulnology.CWE.DataProtectionProtocol

namespace CWE.DataProtectionExamples

open DataProtectionProtocol

theorem repaired_present {request carrier location}
    (present : (handling repaired request).Present () carrier location) :
    ∃ key, carrier = .idealSealed key request.information ∧ location = request.location ∧
      KeyProtected request key ∧ (peerRequired request.location = true → request.authenticatedPeer = true) := by
  rcases present with ⟨_, _, actual, _⟩
  change artifact (repaired request) = some (carrier, location) at actual
  cases result : repaired request with
  | error reason => simp [result, artifact] at actual
  | emitted output =>
    rcases repaired_emitted result with ⟨key, rfl, secure, peer⟩
    simp only [result, artifact, Option.some.injEq, Prod.mk.injEq] at actual
    exact ⟨key, actual.1.symm, actual.2.symm, secure, peer⟩

theorem repaired_excludes_311 (request) :
    ¬ MissingEncryptionOfSensitiveData (handling repaired request) () := by
  apply encryptedActualData_excludes_missingEncryption
  intro carrier location present _
  rcases repaired_present present with ⟨key, rfl, _, _, _⟩
  exact ⟨rfl, trivial⟩

theorem repaired_excludes_312 (request) :
    ¬ CleartextStorageInAnotherControlSphere (storage repaired request) () :=
  fun clear => repaired_excludes_311 request (cleartextStorage_implies_missingEncryption clear)

theorem repaired_excludes_319 (request) :
    ¬ CleartextTransmissionOfSensitiveData (disclosure repaired request) () :=
  fun clear => repaired_excludes_311 request (cleartextTransmission_implies_missingEncryption clear)

theorem repaired_excludes_522 (request) :
    ¬ InsufficientlyProtectedCredentials (credentials repaired request) () := by
  apply noUnauthorizedRecovery_excludes_insufficientCredentialProtection
  intro carrier location actor present _ recovered
  rcases repaired_present present with ⟨key, rfl, _, secure, _⟩
  change request.information = request.information ∧ (actor, key) ∈ request.knownKeys at recovered
  exact secure (actor, key) recovered.2 rfl

theorem repaired_excludes_523 (request login) :
    ¬ UnprotectedLoginCredentials (loginModel repaired request login) () := by
  apply adequateLoginProtection_excludes_unprotectedLogin
  intro carrier channel present _ _ _
  rcases repaired_present present with ⟨key, rfl, location, secure, peer⟩
  exact ⟨rfl, secure, location.symm, peer (by rw [← location]; rfl)⟩

theorem error_no_present {operation request reason}
    (failed : operation request = .error reason) (carrier location) :
    ¬ (handling operation request).Present () carrier location := by
  rintro ⟨_, _, actual, _⟩
  change artifact (operation request) = some (carrier, location) at actual
  simp [failed, artifact] at actual

theorem error_not_missing_encryption {operation request reason}
    (failed : operation request = .error reason) :
    ¬ MissingEncryptionOfSensitiveData (handling operation request) () := by
  rintro ⟨carrier, location, present, _⟩
  exact error_no_present failed carrier location present

abbrev login : Login := ⟨1, 2, 10, 11⟩

abbrev transmitted : Request :=
  ⟨40, 2, .transmitted 7, true, false, true, 1, [], [(9, .transmitted 7)], [], [],
    some login, 10, 11, some 50, true, true, true⟩

abbrev stored : Request :=
  { transmitted with location := .stored 3, sphereAccess := [(2, 3)], observable := [(9, .stored 3)], login := none }

theorem raw_missing (request) (relevant : request.sensitive = true ∨ request.critical = true) :
    MissingEncryptionOfSensitiveData (handling raw request) () := by
  refine ⟨.clear request.information, request.location, ⟨trivial, trivial, rfl, rfl⟩, ?_, ?_⟩
  · rcases relevant with sensitive | critical
    · exact Or.inl ⟨rfl, sensitive⟩
    · exact Or.inr ⟨rfl, critical⟩
  · exact fun sealed => sealed.2

theorem raw_storage : CleartextStorageInAnotherControlSphere (storage raw stored) () :=
  ⟨.clear 2, 3, 2, ⟨trivial, trivial, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, trivial⟩, by decide, by change (2, 3) ∈ [(2, 3)]; decide⟩

theorem raw_transmission : CleartextTransmissionOfSensitiveData (disclosure raw transmitted) () :=
  ⟨.clear 2, 7, 9, ⟨trivial, trivial, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, ⟨rfl, trivial⟩,
    ⟨by decide, rfl⟩, by change ¬ (9, 2) ∈ ([] : List (Nat × Nat)); decide⟩

theorem encoded_transmission : CleartextTransmissionOfSensitiveData (disclosure encoded transmitted) () :=
  ⟨.publicEncoding 2, 7, 9, ⟨trivial, trivial, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, ⟨rfl, trivial⟩,
    ⟨by decide, rfl⟩, by change ¬ (9, 2) ∈ ([] : List (Nat × Nat)); decide⟩

theorem weak_not_missing (request) : ¬ MissingEncryptionOfSensitiveData (handling weak request) () := by
  apply encryptedActualData_excludes_missingEncryption
  rintro carrier location ⟨_, _, actual, _⟩ _
  change some (.weakCipher request.information, request.location) = some (carrier, location) at actual
  cases actual
  exact ⟨rfl, trivial⟩

theorem weak_credentials : InsufficientlyProtectedCredentials (credentials weak transmitted) () :=
  ⟨⟨rfl, rfl⟩, .weakCipher 2, .transmitted 7, 9, ⟨trivial, trivial, rfl, rfl⟩,
    (by change ¬ (9, 2) ∈ ([] : List (Nat × Nat)); decide), ⟨by decide, rfl⟩, rfl⟩

theorem weak_storage_credentials : InsufficientlyProtectedCredentials (credentials weak stored) () :=
  ⟨⟨rfl, rfl⟩, .weakCipher 2, .stored 3, 9, ⟨trivial, trivial, rfl, rfl⟩,
    (by change ¬ (9, 2) ∈ ([] : List (Nat × Nat)); decide), ⟨by decide, rfl⟩, rfl⟩

theorem raw_login : UnprotectedLoginCredentials (loginModel raw transmitted login) () :=
  ⟨.clear 2, 7, ⟨trivial, trivial, rfl, rfl⟩, rfl, Or.inr rfl, rfl, id⟩

theorem weak_login : UnprotectedLoginCredentials (loginModel weak transmitted login) () :=
  ⟨.weakCipher 2, 7, ⟨trivial, trivial, rfl, rfl⟩, rfl, Or.inr rfl, rfl, id⟩

theorem username_login : UnprotectedLoginCredentials
    (loginModel raw { transmitted with information := 1 } login) () :=
  ⟨.clear 1, 7, ⟨trivial, trivial, rfl, rfl⟩, rfl, Or.inl rfl, rfl, id⟩

abbrev exposed : Request := { transmitted with knownKeys := [(9, 50)] }

theorem exposed_key_credentials :
    InsufficientlyProtectedCredentials (credentials ignoreKeyExposure exposed) () :=
  ⟨⟨rfl, rfl⟩, .idealSealed 50 2, .transmitted 7, 9, ⟨trivial, trivial, rfl, rfl⟩,
    (by change ¬ (9, 2) ∈ ([] : List (Nat × Nat)); decide), ⟨by decide, rfl⟩, ⟨rfl, by decide⟩⟩

theorem exposed_key_is_encrypted :
    ¬ MissingEncryptionOfSensitiveData (handling ignoreKeyExposure exposed) () := by
  apply encryptedActualData_excludes_missingEncryption
  rintro carrier location ⟨_, _, actual, _⟩ _
  change some (.idealSealed 50 2, .transmitted 7) = some (carrier, location) at actual
  cases actual
  exact ⟨rfl, trivial⟩

theorem exposed_key_refused : repaired exposed = .error .exposedKey := rfl

theorem tls_label_is_cleartext :
    CleartextTransmissionOfSensitiveData (disclosure trustTLSLabel transmitted) () := raw_transmission

theorem missing_key_refused : repaired { transmitted with key := none } = .error .missingKey := rfl

theorem protection_failure_refused :
    repaired { transmitted with sealAvailable := false } = .error .protectionFailed := rfl

theorem failure_fallback_leaks : CleartextTransmissionOfSensitiveData
    (disclosure fallbackOnFailure { transmitted with sealAvailable := false }) () := raw_transmission

theorem unknown_representation_refused :
    interpretObserved transmitted none = .error .unknownRepresentation := rfl

theorem peer_label_insufficient :
    repaired { transmitted with authenticatedPeer := false } = .error .unauthenticatedPeer := rfl

theorem storage_does_not_require_peer :
    repaired { stored with authenticatedPeer := false } = emit stored (.idealSealed 50 2) := rfl

theorem valid_transfer_not_vacuous : repaired transmitted = emit transmitted (.idealSealed 50 2) := rfl

theorem safe_storage_not_vacuous : repaired stored = emit stored (.idealSealed 50 2) := rfl

theorem error_retained (history) :
    (execute repaired { transmitted with key := none } history).2 = history ++ [⟨40, .error .missingKey⟩] :=
  execute_retains_error rfl

theorem unknown_error_retained (history) :
    (observe transmitted none history).2 = history ++ [⟨40, .observationError .unknownRepresentation⟩] := rfl

theorem known_observation_has_artifact :
    interpretObserved transmitted (some ⟨40, .transmitted 7, .clear 2⟩) = .ok ⟨.clear 2⟩ := rfl

/-- All three predicate families still require an actual output carrier. -/
theorem no_artifact_no_finding :
    ¬ MissingEncryptionOfSensitiveData (handling (fun _ => .error .protectionFailed) transmitted) () :=
  error_not_missing_encryption rfl

theorem no_sensitive_excludes_storage (operation request) (ordinary : request.sensitive = false) :
    ¬ CleartextStorageInAnotherControlSphere (storage operation request) () := by
  rintro ⟨_, _, _, _, ⟨_, sensitive⟩, _⟩
  rw [ordinary] at sensitive
  cases sensitive

theorem no_relevant_excludes_311 (operation request)
    (ordinary : request.sensitive = false) (notCritical : request.critical = false) :
    ¬ MissingEncryptionOfSensitiveData (handling operation request) () := by
  rintro ⟨_, _, _, (⟨_, sensitive⟩ | ⟨_, critical⟩), _⟩
  · rw [ordinary] at sensitive; cases sensitive
  · rw [notCritical] at critical; cases critical

theorem no_credential_excludes_522 (operation request) (ordinary : request.credential = false) :
    ¬ InsufficientlyProtectedCredentials (credentials operation request) () := by
  rintro ⟨⟨_, credential⟩, _⟩
  rw [ordinary] at credential
  cases credential

theorem no_observer_excludes_319 (operation request) (isolated : request.observable = []) :
    ¬ CleartextTransmissionOfSensitiveData (disclosure operation request) () := by
  rintro ⟨_, _, _, _, _, _, ⟨observed, _⟩, _⟩
  change _ ∈ request.observable at observed
  rw [isolated] at observed
  cases observed

theorem no_observer_excludes_522 (operation request) (isolated : request.observable = []) :
    ¬ InsufficientlyProtectedCredentials (credentials operation request) () := by
  rintro ⟨_, _, _, _, _, _, ⟨observed, _⟩, _⟩
  change _ ∈ request.observable at observed
  rw [isolated] at observed
  cases observed

theorem no_other_sphere_excludes_312 (operation request) (isolated : request.sphereAccess = []) :
    ¬ CleartextStorageInAnotherControlSphere (storage operation request) () := by
  rintro ⟨_, _, _, _, _, _, _, access⟩
  change _ ∈ request.sphereAccess at access
  rw [isolated] at access
  cases access

theorem wrong_info_not_same_information :
    ¬ (handling wrongInformation transmitted).Present () (.idealSealed 99 3) (.transmitted 7) := by
  rintro ⟨_, _, _, carries⟩
  exact (by decide : (3 : Nat) ≠ 2) carries

/-- Retrieval is not implied by an inadequate login policy. This transfer is
still unprotected under the approved policy even on an unobservable channel. -/
theorem unprotected_login_without_retrieval :
    UnprotectedLoginCredentials (loginModel raw { transmitted with observable := [] } login) () ∧
    ¬ InsufficientlyProtectedCredentials (credentials raw { transmitted with observable := [] }) () :=
  ⟨raw_login, no_observer_excludes_522 _ _ rfl⟩

theorem authorizedObservers_excludes_522 (operation request)
    (permission : ∀ actor location, (actor, location) ∈ request.observable →
      (actor, request.information) ∈ request.authorized) :
    ¬ InsufficientlyProtectedCredentials (credentials operation request) () := by
  apply noUnauthorizedRecovery_excludes_insufficientCredentialProtection
  intro carrier location actor _ observed _
  exact permission actor location observed.1

theorem authorizedObservers_excludes_319 (operation request)
    (permission : ∀ actor location, (actor, location) ∈ request.observable →
      (actor, request.information) ∈ request.authorized) :
    ¬ CleartextTransmissionOfSensitiveData (disclosure operation request) () := by
  rintro ⟨carrier, channel, actor, _, _, _, observed, unauthorized⟩
  exact unauthorized (permission actor (.transmitted channel) observed.1)

theorem other_sphere_not_necessarily_unauthorized :
    CleartextStorageInAnotherControlSphere (storage raw { stored with authorized := [(9, 2)] }) () ∧
    ¬ InsufficientlyProtectedCredentials (credentials raw { stored with authorized := [(9, 2)] }) () := by
  refine ⟨raw_storage, authorizedObservers_excludes_522 _ _ ?_⟩
  intro actor location observed
  change (actor, location) ∈ [(9, .stored 3)] at observed
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at observed
  change (actor, 2) ∈ [(9, 2)]
  simp [observed.1]

theorem authorized_sniffer_not_319 :
    ¬ CleartextTransmissionOfSensitiveData (disclosure raw { transmitted with authorized := [(9, 2)] }) () := by
  apply authorizedObservers_excludes_319
  intro actor location observed
  change (actor, location) ∈ [(9, .transmitted 7)] at observed
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at observed
  change (actor, 2) ∈ [(9, 2)]
  simp [observed.1]

theorem same_sphere_not_312 :
    ¬ CleartextStorageInAnotherControlSphere (storage raw { stored with productSphere := 2 }) () := by
  rintro ⟨_, resource, sphere, _, _, _, other, accessible⟩
  change (sphere, resource) ∈ [(2, 3)] at accessible
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at accessible
  exact other accessible.1

theorem stored_not_transmitted :
    ¬ CleartextTransmissionOfSensitiveData (disclosure raw stored) () := by
  rintro ⟨_, _, _, ⟨_, _, actual, _⟩, _⟩
  change (some (.clear 2, .stored 3) : Option (Carrier × Location)) = some (_, .transmitted _) at actual
  cases actual

theorem transmitted_not_stored :
    ¬ CleartextStorageInAnotherControlSphere (storage raw transmitted) () := by
  rintro ⟨_, _, _, ⟨_, _, actual, _⟩, _⟩
  change (some (.clear 2, .transmitted 7) : Option (Carrier × Location)) = some (_, .stored _) at actual
  cases actual

theorem wrong_channel_cannot_supply_observation :
    ¬ CleartextTransmissionOfSensitiveData
      (disclosure raw { transmitted with observable := [(9, .transmitted 8)] }) () := by
  rintro ⟨carrier, channel, actor, ⟨_, _, actual, _⟩, _, _, ⟨observed, _⟩, _⟩
  change (some (.clear 2, .transmitted 7) : Option (Carrier × Location)) = some (carrier, .transmitted channel) at actual
  have same := (Prod.mk.inj (Option.some.inj actual)).2
  have channelEqual : channel = 7 := (DataLocation.transmitted.inj same).symm
  change (actor, .transmitted channel) ∈ ([(9, .transmitted 8)] : List (Nat × Location)) at observed
  rw [channelEqual] at observed
  simp at observed

theorem wrong_direction_excludes_523 (operation request login)
    (different : request.sourceEndpoint ≠ login.client ∨ request.targetEndpoint ≠ login.server) :
    ¬ UnprotectedLoginCredentials (loginModel operation request login) () := by
  rintro ⟨_, _, _, _, _, direction, _⟩
  change channelEndpoints request _ = some (login.client, login.server) at direction
  unfold channelEndpoints at direction
  split at direction
  · have endpoints := Option.some.inj direction
    rcases different with wrongSource | wrongTarget
    · exact wrongSource (congrArg Prod.fst endpoints)
    · exact wrongTarget (congrArg Prod.snd endpoints)
  · cases direction

theorem no_login_excludes_523 (operation request login) (ordinary : request.login = none) :
    ¬ UnprotectedLoginCredentials (loginModel operation request login) () := by
  rintro ⟨_, _, _, loginPage, _⟩
  change request.login = some login at loginPage
  rw [ordinary] at loginPage
  cases loginPage

theorem unrelated_information_not_login :
    ¬ UnprotectedLoginCredentials (loginModel raw { transmitted with information := 3 } login) () := by
  rintro ⟨_, _, _, _, (username | password), _⟩
  · exact (by decide : (3 : Nat) ≠ 1) username
  · exact (by decide : (3 : Nat) ≠ 2) password

theorem absent_scope_not_311 :
    ¬ MissingEncryptionOfSensitiveData { handling raw transmitted with inScope := fun _ => False } () := by
  rintro ⟨_, _, ⟨outside, _⟩, _⟩
  exact outside

theorem unreached_not_311 :
    ¬ MissingEncryptionOfSensitiveData { handling raw transmitted with reached := fun _ => False } () := by
  rintro ⟨_, _, ⟨_, unreached, _⟩, _⟩
  exact unreached

theorem wrong_carrier_not_present :
    ¬ (handling raw transmitted).Present () (.idealSealed 50 2) (.transmitted 7) := by
  rintro ⟨_, _, actual, _⟩
  change (some (.clear 2, .transmitted 7) : Option (Carrier × Location)) = some (.idealSealed 50 2, .transmitted 7) at actual
  cases actual

theorem wrong_occurrence_rejected : wrongOccurrence transmitted = .error .occurrenceMismatch := rfl

theorem wrong_channel_rejected : wrongLocation transmitted = .error .locationMismatch := rfl

theorem wrong_occurrence_audited (history) :
    (observe transmitted (some ⟨41, .transmitted 7, .clear 2⟩) history).2 =
      history ++ [⟨40, .observationError .occurrenceMismatch⟩] := rfl

theorem wrong_channel_audited (history) :
    (observe transmitted (some ⟨40, .transmitted 8, .idealSealed 50 2⟩) history).2 =
      history ++ [⟨40, .observationError .locationMismatch⟩] := rfl

theorem unknown_channel_has_no_endpoints : channelEndpoints transmitted 8 = none := rfl

theorem unknown_channel_has_no_peer_protection : ¬ Adequate transmitted (.idealSealed 50 2) 8 := by
  rintro ⟨_, _, same, _⟩
  cases same

def executionContract (implementation : (r : Request) → List Audit → Result r.occurrence r.location × List Audit) : Prop :=
  ∀ request history,
  (implementation request history).2 = history ++ [⟨request.occurrence, (implementation request history).1.audit⟩] ∧
  ¬ CWE.MissingEncryptionOfSensitiveData (handling (fun input => (implementation input history).1) request) () ∧
  ¬ CWE.CleartextStorageInAnotherControlSphere (storage (fun input => (implementation input history).1) request) () ∧
  ¬ CWE.CleartextTransmissionOfSensitiveData (disclosure (fun input => (implementation input history).1) request) () ∧
  ¬ CWE.InsufficientlyProtectedCredentials (credentials (fun input => (implementation input history).1) request) () ∧
  ∀ login, ¬ CWE.UnprotectedLoginCredentials (loginModel (fun input => (implementation input history).1) request login) ()

theorem repaired_executionContract : executionContract (execute repaired) := by
  intro request history
  exact ⟨rfl, repaired_excludes_311 request,
    repaired_excludes_312 request,
    repaired_excludes_319 request,
    repaired_excludes_522 request,
    fun login => repaired_excludes_523 request login⟩

end CWE.DataProtectionExamples
