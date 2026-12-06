import Vulnology.CWE.CookieCleartextModel
import Vulnology.Mod.BrowserStorageRuntime
import Vulnology.CWE.CookieCleartextInterpretation

namespace CWE.CookieCleartextRuntime
open BrowserStorageRuntime

theorem encrypted_choice_really_encrypts (key : Nat) (choice : Representation) (information : Nat) :
    DataProtectionProtocol.encrypted (represent (encryptedChoice key choice) information) := by
  cases choice <;> trivial

theorem adapter_preserves_unknown_representation (key : Nat) (source : CookieSource)
    (unknown : source.representation = none) : (adaptSource key source).representation = none := by
  simp [adaptSource,unknown]

theorem adapter_keeps_the_actual_expression_values_and_expiration (key : Nat) (source : CookieSource) :
    (adaptSource key source).expression = source.expression ∧
    (adaptSource key source).values = source.values ∧
    (adaptSource key source).expiration = source.expiration ∧
    (adaptSource key source).attributes = source.attributes ∧
    (adaptSource key source).cookie = source.cookie ∧
    (adaptSource key source).context = source.context := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem successful_bind {Error Value Output : Type} {operation : Except Error Value}
    {continuation : Value → Except Error Output} {result : Output}
    (actual : operation.bind continuation = .ok result) :
    ∃ value, operation = .ok value ∧ continuation value = .ok result := by
  cases operation with
  | error reason => simp [Except.bind] at actual
  | ok value => exact ⟨value,rfl,actual⟩

theorem adapted_actual_issue_is_encrypted {key policy now version source packet}
    (actual : BrowserStorageRuntime.cookie false policy now version (adaptSource key source) = .ok packet) :
    packetEncrypted packet = true := by
  cases rendered : render policy version source.values source.expression with
  | error reason => simp [BrowserStorageRuntime.cookie,adaptSource,rendered,bind,Except.bind,pure,Except.pure] at actual
  | ok values =>
      cases values with
      | nil => simp [BrowserStorageRuntime.cookie,adaptSource,rendered,bind,Except.bind,pure,Except.pure] at actual
      | cons information rest =>
          cases rest with
          | cons next rest => simp [BrowserStorageRuntime.cookie,adaptSource,rendered,bind,Except.bind,pure,Except.pure] at actual
          | nil =>
              cases sensitive : classify policy information with
              | error reason => simp [BrowserStorageRuntime.cookie,adaptSource,rendered,sensitive,bind,Except.bind,pure,Except.pure] at actual
              | ok approved =>
                  cases attributes : source.attributes with
                  | none => simp [BrowserStorageRuntime.cookie,adaptSource,rendered,sensitive,attributes,require,CheckedInput.require,bind,Except.bind,pure,Except.pure] at actual
                  | some settings =>
                      cases choice : source.representation with
                      | none => simp [BrowserStorageRuntime.cookie,adaptSource,rendered,sensitive,attributes,choice,require,CheckedInput.require,bind,Except.bind,pure,Except.pure] at actual
                      | some selected =>
                          cases configured : lifetime now source.expiration with
                          | error reason => simp [BrowserStorageRuntime.cookie,adaptSource,rendered,sensitive,attributes,choice,configured,require,CheckedInput.require,bind,Except.bind,pure,Except.pure] at actual
                          | ok lifetime =>
                              simp only [BrowserStorageRuntime.cookie,adaptSource,rendered,sensitive,attributes,choice,configured,
                                Option.map,require,CheckedInput.require,bind,Except.bind,pure,Except.pure] at actual
                              split at actual
                              · contradiction
                              · cases actual
                                simpa [packetEncrypted] using encrypted_choice_really_encrypts key selected information

private theorem lookup_preserves_property {Key Value : Type} [BEq Key]
    {missing ambiguous : Failure} {key : Key} {entries : List (Key × Value)} {value : Value}
    (property : Value → Prop) (all : ∀ entry ∈ entries, property entry.2)
    (actual : lookup missing ambiguous key entries = .ok value) : property value := by
  cases filtered : entries.filter (fun entry => entry.1 == key) with
  | nil => simp [lookup,CheckedInput.lookupUnique,filtered] at actual
  | cons entry rest =>
      cases rest with
      | nil =>
          have same : entry.2 = value := by simpa [lookup,CheckedInput.lookupUnique,filtered] using actual
          have member : entry ∈ entries := (List.mem_filter.mp
            (show entry ∈ entries.filter (fun item => item.1 == key) by rw [filtered]; simp)).1
          exact same ▸ all entry member
      | cons next rest => simp [lookup,CheckedInput.lookupUnique,filtered] at actual

private theorem looked_up_packet_is_encrypted {state : BrowserStorageRuntime.State} {id packet}
    (prior : EncryptedState state)
    (actual : lookup .missingPacket .ambiguousPacket id (state.packets.map (fun packet => (packet.id,packet))) = .ok packet) :
    packetEncrypted packet = true := by
  apply lookup_preserves_property (fun packet => packetEncrypted packet = true) ?_ actual
  intro pair present
  obtain ⟨value,listed,same⟩ := (List.mem_map.mp present : ∃ value ∈ state.packets, (value.id,value) = pair)
  rw [← same]
  exact List.all_eq_true.mp prior.1 value listed

private theorem commit_preserves_encryption {state : BrowserStorageRuntime.State} {value next}
    (prior : EncryptedState state)
    (safe : match value with | Entry.cache _ => True | .cookie cookie => cookieEncrypted cookie = true)
    (actual : commit state value = .ok next) : EncryptedState next := by
  by_cases occupied : state.entries.any (fun current => current.stored.id == value.stored.id) = true
  · simp [commit,occupied,bind,Except.bind] at actual
  · cases credits : require .unknownWriter state.capacity with
    | error reason => simp [commit,occupied,credits,bind,Except.bind,pure,Except.pure] at actual
    | ok capacity =>
        by_cases full : capacity = 0
        · simp [commit,occupied,credits,full,bind,Except.bind,pure,Except.pure] at actual
        · simp only [commit,occupied,if_false,credits,bind,Except.bind,full,pure,Except.pure] at actual
          cases actual
          cases value <;> simp_all [EncryptedState,List.all_append,eventEncrypted]

private theorem cache_preserves_encryption {policy state responseId resource shared disk next}
    (prior : EncryptedState state)
    (actual : cache policy state responseId resource shared disk = .ok next) : EncryptedState next := by
  unfold cache at actual
  obtain ⟨response,_,actual⟩ := successful_bind actual
  by_cases received : responseId ∈ state.receivedPages
  · simp only [received,not_true_eq_false,if_false,pure,Except.pure,bind,Except.bind] at actual
    obtain ⟨extent,_,actual⟩ := successful_bind actual
    cases stored : extent.store with
    | false =>
        simp [stored,pure,Except.pure] at actual
        cases actual
        simpa [EncryptedState,List.all_append,eventEncrypted] using prior
    | true =>
        simp only [stored,Bool.not_true,Bool.false_eq_true,if_false] at actual
        by_cases privateCache : (shared && !extent.shared) = true
        · simp [privateCache,bind,Except.bind] at actual
        · simp only [privateCache,if_false,pure,Except.pure,bind,Except.bind] at actual
          obtain ⟨data,_,actual⟩ := successful_bind actual
          obtain ⟨intended,roster⟩ := data
          cases reuse : extent.reuse with
          | revalidate =>
              simp only [reuse,pure,Except.pure,bind,Except.bind] at actual
              exact commit_preserves_encryption prior True.intro actual
          | fresh age =>
              simp only [reuse] at actual
              obtain ⟨now,_,actual⟩ := successful_bind actual
              exact commit_preserves_encryption prior True.intro actual
  · simp [received,bind,Except.bind] at actual

private theorem store_preserves_encryption {state : BrowserStorageRuntime.State} {id resource next}
    (prior : EncryptedState state)
    (actual : storeCookie state id resource = .ok next) : EncryptedState next := by
  unfold storeCookie at actual
  obtain ⟨packet,found,actual⟩ := successful_bind actual
  have safe := looked_up_packet_is_encrypted prior found
  by_cases received : id ∈ state.receivedCookies
  · simp only [received,not_true_eq_false,if_false,pure,Except.pure,bind,Except.bind] at actual
    cases configured : packet.lifetime with
    | delete =>
        simp only [configured,pure,Except.pure] at actual
        cases actual
        simpa [EncryptedState,List.all_append,eventEncrypted] using prior
    | session =>
        simp only [configured] at actual
        apply commit_preserves_encryption prior ?_ actual
        simpa [cookieEncrypted,packetEncrypted] using safe
    | persistent expiresAt =>
        simp only [configured] at actual
        obtain ⟨now,_,actual⟩ := successful_bind actual
        by_cases expired : expiresAt ≤ now
        · simp [expired,bind,Except.bind] at actual
        · simp only [expired,if_false,pure,Except.pure,bind,Except.bind] at actual
          apply commit_preserves_encryption prior ?_ actual
          simpa [cookieEncrypted,packetEncrypted] using safe
  · simp [received,bind,Except.bind] at actual

private theorem raw_read_preserves_encryption {policy state target actor next}
    (prior : EncryptedState state)
    (actual : rawRead policy state target actor = .ok next) : EncryptedState next := by
  unfold rawRead at actual
  obtain ⟨value,_,actual⟩ := successful_bind actual
  cases value with
  | cache cache =>
      obtain ⟨reader,_,actual⟩ := successful_bind actual
      by_cases allowed : reader.allowed = true
      · simp [allowed,pure,Except.pure,bind,Except.bind] at actual
        cases actual
        simpa [EncryptedState,List.all_append,eventEncrypted] using prior
      · simp [allowed,pure,Except.pure,bind,Except.bind] at actual
  | cookie cookie =>
      obtain ⟨allowed,_,actual⟩ := successful_bind actual
      cases allowed <;> simp [pure,Except.pure,bind,Except.bind] at actual
      cases actual
      simpa [EncryptedState,List.all_append,eventEncrypted] using prior

private theorem recovery_preserves_encryption {policy state target actor next}
    (prior : EncryptedState state)
    (actual : recover policy state target actor = .ok next) : EncryptedState next := by
  unfold recover at actual
  obtain ⟨value,_,actual⟩ := successful_bind actual
  by_cases read : Event.read target value.stored.version actor value.stored.payload ∈ state.trace
  · simp only [read,not_true_eq_false,if_false,pure,Except.pure,bind,Except.bind] at actual
    obtain ⟨values,_,actual⟩ := successful_bind actual
    cases actual
    simpa [EncryptedState,List.all_append,eventEncrypted] using prior
  · simp [read,bind,Except.bind] at actual

private theorem restart_preserves_encryption {state : BrowserStorageRuntime.State} {next}
    (prior : EncryptedState state) (actual : restart state = .ok next) : EncryptedState next := by
  unfold restart at actual
  obtain ⟨retained,_,actual⟩ := successful_bind actual
  simp only [pure,Except.pure] at actual
  cases actual
  simpa [EncryptedState,List.all_append,eventEncrypted] using prior

theorem actual_cleartext_cookie_satisfies_315 (execution : Execution) (cookie : Cookie)
    (carrier : Carrier) (information : Nat)
    (stored : cookieProduced execution cookie) (present : carrier ∈ cookie.payload)
    (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true)
    (clear : DataProtectionProtocol.cleartext carrier) :
    CleartextSensitiveCookie (currentModel execution) () := by
  exact ⟨cookie,information,⟨True.intro,stored,⟨carrier,present,contains⟩,sensitive⟩,
    stored,carrier,present,contains,clear⟩

theorem actual_historical_cleartext_cookie_satisfies_315 (execution : Execution) (occurrence : Nat)
    (cookie : Cookie) (carrier : Carrier) (information : Nat)
    (committed : execution.result.state.trace[occurrence]? = some (.cookieStored cookie))
    (present : carrier ∈ cookie.payload) (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true)
    (clear : DataProtectionProtocol.cleartext carrier) :
    CleartextSensitiveCookie (historicalModel execution) occurrence := by
  exact ⟨cookie,information,⟨True.intro,committed,⟨carrier,present,contains⟩,sensitive⟩,
    committed,carrier,present,contains,clear⟩

theorem encrypted_actual_events_exclude_current_315 (execution : Execution)
    (safe : execution.result.state.trace.all eventEncrypted = true) :
    ¬ CleartextSensitiveCookie (currentModel execution) () := by
  rintro ⟨cookie,information,_,committed,carrier,present,_,clear⟩
  have event : Event.cookieStored cookie ∈ execution.result.state.trace := committed.2
  have checked := List.all_eq_true.mp safe (.cookieStored cookie) event
  change cookie.payload.all (fun carrier => decide (DataProtectionProtocol.encrypted carrier)) = true at checked
  have encrypted := of_decide_eq_true (List.all_eq_true.mp checked carrier present)
  exact (DataProtectionProtocol.cleartext_iff_not_encrypted carrier).mp clear encrypted

theorem encrypted_actual_events_exclude_every_historical_315 (execution : Execution)
    (safe : execution.result.state.trace.all eventEncrypted = true) (occurrence : Nat) :
    ¬ CleartextSensitiveCookie (historicalModel execution) occurrence := by
  rintro ⟨cookie,information,_,committed,carrier,present,_,clear⟩
  have event : Event.cookieStored cookie ∈ execution.result.state.trace := List.mem_of_getElem? committed
  have checked := List.all_eq_true.mp safe (.cookieStored cookie) event
  change cookie.payload.all (fun carrier => decide (DataProtectionProtocol.encrypted carrier)) = true at checked
  have encrypted := of_decide_eq_true (List.all_eq_true.mp checked carrier present)
  exact (DataProtectionProtocol.cleartext_iff_not_encrypted carrier).mp clear encrypted

private theorem adapted_perform_preserves_encryption {key policy state command next}
    (prior : EncryptedState state)
    (actual : perform false policy state (adaptCommand key command) = .ok next) : EncryptedState next := by
  have empty : EncryptedState {state with trace := []} := ⟨prior.1,rfl⟩
  cases command with
  | respond source =>
      dsimp only [adaptCommand,perform] at actual
      obtain ⟨response,_,actual⟩ := successful_bind actual
      cases actual
      exact ⟨prior.1,rfl⟩
  | issue source =>
      dsimp only [adaptCommand,perform] at actual
      obtain ⟨packet,issued,actual⟩ := successful_bind actual
      have safe := adapted_actual_issue_is_encrypted issued
      cases actual
      simp [EncryptedState,List.all_append,eventEncrypted,prior.1,safe]
  | deliverPage id =>
      dsimp only [adaptCommand,perform] at actual
      obtain ⟨response,_,actual⟩ := successful_bind actual
      obtain ⟨available,_,actual⟩ := successful_bind actual
      cases available <;> simp [pure,Except.pure,bind,Except.bind] at actual
      cases actual
      exact ⟨prior.1,rfl⟩
  | deliverCookie id =>
      dsimp only [adaptCommand,perform] at actual
      obtain ⟨packet,_,actual⟩ := successful_bind actual
      obtain ⟨available,_,actual⟩ := successful_bind actual
      cases available <;> simp [pure,Except.pure,bind,Except.bind] at actual
      cases actual
      exact ⟨prior.1,rfl⟩
  | cache id resource shared disk => exact cache_preserves_encryption empty actual
  | storeCookie id resource => exact store_preserves_encryption empty actual
  | read target actor => exact raw_read_preserves_encryption empty actual
  | recover target actor =>
      dsimp only [adaptCommand,perform] at actual
      obtain ⟨recovered,observed,actual⟩ := successful_bind actual
      have safe := recovery_preserves_encryption prior observed
      cases actual
      refine ⟨safe.1,List.all_eq_true.mpr ?_⟩
      intro event member
      exact List.all_eq_true.mp safe.2 event (List.mem_of_mem_drop member)
  | restart => exact restart_preserves_encryption empty actual
  | clock time =>
      cases actual
      exact ⟨prior.1,rfl⟩
  | writeCache resource values expression representation =>
      dsimp only [adaptCommand,perform] at actual
      obtain ⟨entry,_,actual⟩ := successful_bind actual
      cases entry with
      | cookie cookie => contradiction
      | cache cache =>
          obtain ⟨choice,_,actual⟩ := successful_bind actual
          obtain ⟨content,_,actual⟩ := successful_bind actual
          cases actual
          exact ⟨prior.1,rfl⟩
  | revalidate resource approved =>
      dsimp only [adaptCommand,perform] at actual
      obtain ⟨entry,_,actual⟩ := successful_bind actual
      cases entry with
      | cookie cookie => contradiction
      | cache cache =>
          obtain ⟨approved,_,actual⟩ := successful_bind actual
          cases approved <;> simp [pure,Except.pure,bind,Except.bind] at actual
          cases actual
          exact ⟨prior.1,rfl⟩
  | reuse resource actor =>
      dsimp only [adaptCommand,perform] at actual
      obtain ⟨entry,_,actual⟩ := successful_bind actual
      cases entry with
      | cookie cookie => contradiction
      | cache cache =>
          cases reuse : cache.extent.reuse with
          | revalidate =>
              by_cases validated : cache.validated = true
              · simp only [reuse,validated,Bool.not_true,Bool.false_eq_true,if_false,pure,Except.pure,bind,Except.bind] at actual
                obtain ⟨read,observed,actual⟩ := successful_bind actual
                have safe := raw_read_preserves_encryption empty observed
                cases actual
                simpa [EncryptedState,replace,List.all_append,eventEncrypted] using safe
              · simp [reuse,validated,pure,Except.pure,bind,Except.bind] at actual
          | fresh age =>
              simp only [reuse] at actual
              obtain ⟨now,_,actual⟩ := successful_bind actual
              obtain ⟨expiresAt,_,actual⟩ := successful_bind actual
              by_cases expired : now > expiresAt
              · simp [expired,bind,Except.bind] at actual
              · simp only [expired,if_false,pure,Except.pure,bind,Except.bind] at actual
                obtain ⟨read,observed,actual⟩ := successful_bind actual
                have safe := raw_read_preserves_encryption empty observed
                cases actual
                simpa [EncryptedState,replace,List.all_append,eventEncrypted] using safe

private theorem adapted_step_preserves_encryption {key policy state command next}
    (prior : EncryptedState state)
    (actual : step false policy state (adaptCommand key command) = .ok next) : EncryptedState next := by
  unfold step at actual
  obtain ⟨staged,performed,actual⟩ := successful_bind actual
  have safe := adapted_perform_preserves_encryption prior performed
  obtain ⟨checked,_,actual⟩ := successful_bind actual
  cases checked
  cases actual
  simpa [EncryptedState,List.all_append,eventEncrypted,prior.2] using safe

theorem adapted_actual_run_keeps_packets_and_complete_trace_encrypted
    (key : Nat) (policy : Policy) (commands : List Command) (state : BrowserStorageRuntime.State)
    (prior : EncryptedState state) :
    EncryptedState (run false policy state (commands.map (adaptCommand key))).state := by
  induction commands generalizing state with
  | nil => exact prior
  | cons command rest ih =>
      cases actual : step false policy state (adaptCommand key command) with
      | error reason => simpa [run,actual,EncryptedState,List.all_append,eventEncrypted] using prior
      | ok next => simpa [run,actual] using ih next (adapted_step_preserves_encryption prior actual)

theorem repaired_evaluation_encrypts_its_actual_packets_and_events (key : Nat) (request : Request) :
    EncryptedState (evaluate key true request).state := by
  cases bound : request.policy with
  | none => simp [evaluate,adaptRequest,BrowserStorageRuntime.evaluate,bound,EncryptedState,eventEncrypted]
  | some policy =>
      change EncryptedState (BrowserStorageRuntime.evaluate false (adaptRequest key request)).state
      simp only [BrowserStorageRuntime.evaluate,adaptRequest,bound]
      exact adapted_actual_run_keeps_packets_and_complete_trace_encrypted key policy request.commands (initial policy) ⟨rfl,rfl⟩

theorem repaired_actual_execution_excludes_current_and_every_historical_315
    (key : Nat) (request : Request) (policy : Policy) (bound : request.policy = some policy) :
    ¬ CleartextSensitiveCookie (currentModel (execution key true request policy bound)) () ∧
    (∀ occurrence, ¬ CleartextSensitiveCookie (historicalModel (execution key true request policy bound)) occurrence) ∧
    (execution key true request policy bound).result.state.packets.all packetEncrypted = true := by
  have safe := repaired_evaluation_encrypts_its_actual_packets_and_events key request
  exact ⟨encrypted_actual_events_exclude_current_315 _ safe.2,
    encrypted_actual_events_exclude_every_historical_315 _ safe.2,safe.1⟩

theorem every_result_retains_the_full_prior_audit (key repair request history) :
    (execute key repair request history).2 =
      history ++ [⟨request.occurrence,summarize (evaluate key repair request)⟩] := rfl

end CWE.CookieCleartextRuntime
