import Vulnology.Mod.CookieCleartextRuntime
import VulnologyExamples.BrowserStorageExamples

namespace CWE.CookieCleartextExamples
open BrowserStorageRuntime
open CookieCleartextRuntime hiding evaluate execute execution

def cookiePolicy : Policy := BrowserStorageExamples.cookieOnlyPolicy
def program (approved : Policy) (commands : List Command) : Request := BrowserStorageExamples.request approved commands
def cookieFlow := BrowserStorageExamples.cookieCommands
def evaluateRequest (repair : Bool) (request : Request) := CookieCleartextRuntime.evaluate 50 repair request
def observed (repair : Bool) (request : Request) (approved : Policy) (bound : request.policy = some approved) :=
  CookieCleartextRuntime.execution 50 repair request approved bound

def clearSession : CookieSource := {BrowserStorageExamples.sessionCookie with representation := some .clear}
def clearPersistent : CookieSource := {BrowserStorageExamples.cookie with representation := some .clear}
def encodedSession : CookieSource := {clearSession with representation := some .publicEncoding}
def weakSession : CookieSource := {clearSession with representation := some .weakCipher}
def publicSession : CookieSource := {clearSession with expression := .literal 42}
def sessionPacket : Packet := {BrowserStorageExamples.packet with payload := .clear 777,lifetime := .session}
def sessionEntry : Cookie := {BrowserStorageExamples.storedCookie with payload := [.clear 777],packet := sessionPacket,disk := false,expiresAt := none}
def persistentPacket : Packet := {BrowserStorageExamples.packet with payload := .clear 777}
def persistentEntry : Cookie := {BrowserStorageExamples.storedCookie with payload := [.clear 777],packet := persistentPacket}
def sealedSessionEntry : Cookie := {sessionEntry with payload := [.idealSealed 50 777],packet := {sessionPacket with payload := .idealSealed 50 777}}
def publicEntry : Cookie := {sessionEntry with payload := [.clear 42],packet :=
  {sessionPacket with payload := .clear 42,setter := {sessionPacket.setter with information := 42}}}

def sessionRequest := program cookiePolicy (cookieFlow clearSession)
def persistentRequest := program cookiePolicy (cookieFlow clearPersistent)
def sessionRun := observed false sessionRequest cookiePolicy rfl
def persistentRun := observed false persistentRequest cookiePolicy rfl
def sealedRun := observed false (program cookiePolicy (cookieFlow BrowserStorageExamples.cookie)) cookiePolicy rfl
def repairedPersistentRun := observed true persistentRequest cookiePolicy rfl
def encodedRun := observed false (program cookiePolicy (cookieFlow encodedSession)) cookiePolicy rfl
def encodedEntry : Cookie := {sessionEntry with payload := [.publicEncoding 777],packet := {sessionPacket with payload := .publicEncoding 777}}
def weakRun := observed false (program cookiePolicy (cookieFlow weakSession)) cookiePolicy rfl
def publicRun := observed false (program cookiePolicy (cookieFlow publicSession)) cookiePolicy rfl

private theorem empty_jar_excludes_current (execution : Execution) (empty : execution.result.state.entries = []) :
    ¬ CleartextSensitiveCookie (currentModel execution) () := by
  rintro ⟨cookie,information,_,stored,_⟩
  have current := stored.1
  simp [empty] at current

theorem actual_clear_session_cookie_is_315_but_not_539 :
    CleartextSensitiveCookie (currentModel sessionRun) () ∧
    ¬ SensitiveInformationInPersistentCookie (persistentCookieModel sessionRun) () := by
  constructor
  · apply actual_cleartext_cookie_satisfies_315 sessionRun sessionEntry (.clear 777) 777
    all_goals decide
  · rintro ⟨cookie,information,⟨_,stored,_⟩,_,_,persistent⟩
    have entries : sessionRun.result.state.entries = [.cookie sessionEntry] := by decide
    have same : cookie = sessionEntry := by simpa [cookieProduced,entries] using stored.1
    subst cookie
    simp [sessionEntry] at persistent

theorem actual_clear_persistent_cookie_has_both_315_and_539 :
    CleartextSensitiveCookie (currentModel persistentRun) () ∧
    SensitiveInformationInPersistentCookie (persistentCookieModel persistentRun) () := by
  constructor
  · apply actual_cleartext_cookie_satisfies_315 persistentRun persistentEntry (.clear 777) 777
    all_goals decide
  · apply actual_persistent_cookie_satisfies_539 persistentRun persistentEntry (.clear 777) 777
    all_goals decide

theorem actual_sealed_persistent_cookie_has_539_but_not_315 :
    SensitiveInformationInPersistentCookie (persistentCookieModel sealedRun) () ∧
    ¬ CleartextSensitiveCookie (currentModel sealedRun) () := by
  constructor
  · apply actual_persistent_cookie_satisfies_539 sealedRun BrowserStorageExamples.storedCookie (.idealSealed 50 777) 777
    all_goals decide
  · exact encrypted_actual_events_exclude_current_315 sealedRun (by decide)

theorem repairing_315_preserves_the_actual_persistent_539_cookie :
    ¬ CleartextSensitiveCookie (currentModel repairedPersistentRun) () ∧
    SensitiveInformationInPersistentCookie (persistentCookieModel repairedPersistentRun) () := by
  constructor
  · exact (repaired_actual_execution_excludes_current_and_every_historical_315 50 persistentRequest cookiePolicy rfl).1
  · apply actual_persistent_cookie_satisfies_539 repairedPersistentRun BrowserStorageExamples.storedCookie (.idealSealed 50 777) 777
    all_goals decide

theorem public_encoding_is_still_cleartext_as_the_terminology_note_requires :
    CleartextSensitiveCookie (currentModel encodedRun) () := by
  apply actual_cleartext_cookie_satisfies_315 encodedRun encodedEntry (.publicEncoding 777) 777
  all_goals decide

theorem weak_encryption_is_not_cleartext_without_claiming_confidentiality :
    ¬ CleartextSensitiveCookie (currentModel weakRun) () ∧
    DataProtectionProtocol.recoverableWith [] 1 (.weakCipher 777) 777 :=
  ⟨encrypted_actual_events_exclude_current_315 weakRun (by decide),by decide⟩

theorem nonsensitive_clear_cookie_is_a_legal_non_315_case :
    publicRun.result.outcome = .done ∧ ¬ CleartextSensitiveCookie (currentModel publicRun) () := by
  constructor
  · decide
  · rintro ⟨cookie,information,⟨_,stored,⟨carrier,present,contains⟩,sensitive⟩,_⟩
    have entries : publicRun.result.state.entries = [.cookie publicEntry] := by decide
    have same : cookie = publicEntry := by simpa [cookieProduced,entries] using stored.1
    subst cookie
    have same : carrier = .clear 42 := by simpa [publicEntry] using present
    subst carrier
    have same : information = 42 := by
      simpa [DataProtectionProtocol.Carrier.information] using
        ((DataProtectionProtocol.carries_iff_information (.clear 42) information).mp contains).symm
    subst information
    have classified : classify publicRun.policy 42 = .ok false := by decide
    change classify publicRun.policy 42 = .ok true at sensitive
    rw [classified] at sensitive
    contradiction

def headerRun := observed false (program cookiePolicy [.issue clearPersistent]) cookiePolicy rfl

theorem a_setter_and_header_without_a_real_cookie_store_has_no_current_315 :
    headerRun.result.state.packets.length = 1 ∧
    ¬ CleartextSensitiveCookie (currentModel headerRun) () :=
  ⟨by decide,empty_jar_excludes_current headerRun (by decide)⟩

def deleteRequest := program cookiePolicy (cookieFlow clearSession ++
  [.issue {clearSession with expiration := some [.maxAge 0]},.deliverCookie 3,.storeCookie 3 200])
def deletedRun := observed false deleteRequest cookiePolicy rfl

theorem deletion_clears_current_315_without_erasing_the_actual_historical_occurrence :
    ¬ CleartextSensitiveCookie (currentModel deletedRun) () ∧
    CleartextSensitiveCookie (historicalModel deletedRun) 5 := by
  constructor
  · exact empty_jar_excludes_current deletedRun (by decide)
  · apply actual_historical_cleartext_cookie_satisfies_315 deletedRun 5 sessionEntry (.clear 777) 777
    all_goals decide

def expiredRun := observed false (program cookiePolicy (cookieFlow clearPersistent ++ [.clock 701,.restart])) cookiePolicy rfl

theorem actual_expiry_clears_current_315_but_retains_the_prior_persistent_snapshot :
    ¬ CleartextSensitiveCookie (currentModel expiredRun) () ∧
    CleartextSensitiveCookie (historicalModel expiredRun) 5 := by
  constructor
  · exact empty_jar_excludes_current expiredRun (by decide)
  · apply actual_historical_cleartext_cookie_satisfies_315 expiredRun 5 persistentEntry (.clear 777) 777
    all_goals decide

def restartedSessionRun := observed false (program cookiePolicy (cookieFlow clearSession ++ [.restart])) cookiePolicy rfl

theorem a_real_restart_clears_session_storage_but_not_its_historical_315 :
    ¬ CleartextSensitiveCookie (currentModel restartedSessionRun) () ∧
    CleartextSensitiveCookie (historicalModel restartedSessionRun) 5 := by
  constructor
  · exact empty_jar_excludes_current restartedSessionRun (by decide)
  · apply actual_historical_cleartext_cookie_satisfies_315 restartedSessionRun 5 sessionEntry (.clear 777) 777
    all_goals decide

def recoveryPolicy : Policy := {cookiePolicy with access := some [((1,200),true)],knownKeys := some [(1,50)]}
def recoveryRequest := program recoveryPolicy (cookieFlow clearPersistent ++ [.read (.cookie 200) 1,.recover (.cookie 200) 1])

theorem repaired_storage_read_and_recovery_succeed_with_real_key_knowledge :
    (evaluateRequest true recoveryRequest).outcome = .done ∧
    (evaluateRequest true recoveryRequest).state.trace.getLast? = some (.recovered (.cookie 200) 1 [777]) := by decide

def missingKeyRequest : Request := {recoveryRequest with policy := some {recoveryPolicy with knownKeys := none},commands := recoveryRequest.commands ++ [.clock 900]}

theorem unknown_required_keys_are_retained_after_the_real_repaired_store_and_read :
    (evaluateRequest true missingKeyRequest).outcome = .error .unknownKeys ∧
    (evaluateRequest true missingKeyRequest).state.now = some 100 := by decide

theorem unknown_representation_and_expiry_remain_the_original_typed_errors :
    (evaluateRequest true (program cookiePolicy [.issue {clearSession with representation := none}])).outcome = .error .unknownRepresentation ∧
    (evaluateRequest true (program cookiePolicy [.issue {clearSession with expiration := none}])).outcome = .error .unknownExpiration := by decide

theorem repair_keeps_delete_legal_without_writer_clock_or_key_recovery_metadata :
    (evaluateRequest true (program {cookiePolicy with now := none,capacity := none,knownKeys := none}
      (cookieFlow {clearSession with expiration := some [.maxAge 0]}))).outcome = .done ∧
    (evaluateRequest true (program {cookiePolicy with now := none,capacity := none,knownKeys := none}
      (cookieFlow {clearSession with expiration := some [.maxAge 0]}))).state.entries = [] := by decide

def partialRequest := program {cookiePolicy with capacity := some 1} (cookieFlow clearSession ++
  [.issue {publicSession with cookie := 22},.deliverCookie 3,.storeCookie 3 201,.clock 900])

theorem repaired_writer_failure_keeps_the_real_partial_store_first_error_and_stopped_suffix :
    (evaluateRequest true partialRequest).state.entries = [.cookie sealedSessionEntry] ∧
    (evaluateRequest true partialRequest).outcome = .error .writerFull ∧
    (evaluateRequest true partialRequest).state.trace.getLast? = some (.failed .writerFull) ∧
    (evaluateRequest true partialRequest).state.now = some 100 := by decide

def partialRun := observed false partialRequest {cookiePolicy with capacity := some 1} rfl

theorem a_later_real_writer_failure_keeps_the_prior_cleartext_cookie_and_315 :
    partialRun.result.outcome = .error .writerFull ∧
    partialRun.result.state.now = some 100 ∧
    CleartextSensitiveCookie (currentModel partialRun) () := by
  refine ⟨by decide,by decide,?_⟩
  apply actual_cleartext_cookie_satisfies_315 partialRun sessionEntry (.clear 777) 777
  all_goals decide

inductive Legal where
  | sessionSensitive | persistentSensitive | encodedSensitive | weakSensitive | publicClear
  | deleteWithoutWriter | publicPersistent | explicitKeyRecovery
  deriving DecidableEq

def legalProgram : Legal → Request
  | .sessionSensitive => sessionRequest
  | .persistentSensitive => persistentRequest
  | .encodedSensitive => program cookiePolicy (cookieFlow encodedSession)
  | .weakSensitive => program cookiePolicy (cookieFlow weakSession)
  | .publicClear => program cookiePolicy (cookieFlow publicSession)
  | .deleteWithoutWriter => program {cookiePolicy with now := none,capacity := none}
      (cookieFlow {clearSession with expiration := some [.maxAge 0]})
  | .publicPersistent => program cookiePolicy (cookieFlow {clearPersistent with expression := .literal 42})
  | .explicitKeyRecovery => recoveryRequest

theorem all_finite_legal_programs_really_succeed_after_repair (scenario : Legal) :
    (evaluateRequest true (legalProgram scenario)).outcome = .done := by cases scenario <;> decide

theorem arbitrary_old_audit_is_retained_even_when_the_new_execution_partially_fails (history : List Audit) :
    (CookieCleartextRuntime.execute 50 true partialRequest history).2 =
      history ++ [⟨90,⟨.error .writerFull,[
        .attempt .issue,.issued .session,.attempt .deliverCookie,.receivedCookie,.attempt .storeCookie,.cookieStored false,
        .attempt .issue,.issued .session,.attempt .deliverCookie,.receivedCookie,.attempt .storeCookie,.failed .writerFull]⟩⟩] := rfl

end CWE.CookieCleartextExamples
