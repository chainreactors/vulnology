import VulnologyExamples.BrowserStorageExamples

namespace VulnologyTests.Proofs.BrowserStorageExamples

theorem browser_storage_rendered_part_retains_actual_component : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ {policy version source requirements representation input part}
    (actual : renderPart policy version source requirements representation input = .ok part),
part.component = input.1
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.rendered_part_retains_actual_component

theorem browser_storage_rendered_parts_preserve_every_component : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (policy : Policy) (version : Nat) (source : PageSource)
    (requirements : List ((Nat × Component) × Requirement)) (representation : Representation)
    (inputs : List (Component × InformationExposureRuntime.Expr)) (parts : List Part)
    (actual : inputs.mapM (renderPart policy version source requirements representation) = .ok parts),
parts.map Part.component = inputs.map Prod.fst
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.rendered_parts_preserve_every_component

theorem browser_storage_response_contains_the_page_and_all_actual_associated_fields : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ {policy version source result}
    (actual : response policy version source = .ok result),
result.parts.map Part.component = Component.page :: source.fields.map (fun field => Component.field field.id)
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.response_contains_the_page_and_all_actual_associated_fields

theorem browser_storage_sensitive_carrier_is_detected : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ {policy payload carrier information}
    (present : carrier ∈ payload) (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify policy information = .ok true),
sensitivePayload policy payload = true
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.sensitive_carrier_is_detected

theorem browser_storage_actual_readable_cache_satisfies_524 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (cache : Cache)
    (carrier : Carrier) (information : Nat) (reader : Reader)
    (stored : cacheProduced execution cache) (present : carrier ∈ cache.payload)
    (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true)
    (knownReader : reader ∈ cache.readers) (outside : reader.sphere ≠ cache.intended)
    (accessible : reader.allowed = true),
SensitiveInformationInReadableCache (cacheModel execution) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.actual_readable_cache_satisfies_524

theorem browser_storage_actual_omitted_page_policy_satisfies_525 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (response : Response) (part : Part)
    (present : response ∈ execution.result.state.responses)
    (emitted : Event.responded response ∈ execution.result.state.trace)
    (associated : part ∈ response.parts) (omitted : response.policy = none),
InappropriateBrowserCachingPolicy (cachingPolicyModel execution) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.actual_omitted_page_policy_satisfies_525

theorem browser_storage_actual_inappropriate_component_policy_satisfies_525 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (response : Response) (part : Part) (extent : Extent)
    (present : response ∈ execution.result.state.responses)
    (emitted : Event.responded response ∈ execution.result.state.trace)
    (associated : part ∈ response.parts) (applied : response.policy = some extent)
    (inadequate : adequate part.requirement extent = false),
InappropriateBrowserCachingPolicy (cachingPolicyModel execution) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.actual_inappropriate_component_policy_satisfies_525

theorem browser_storage_actual_persistent_cookie_satisfies_539 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (cookie : Cookie)
    (carrier : Carrier) (information : Nat)
    (stored : cookieProduced execution cookie) (present : carrier ∈ cookie.payload)
    (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true)
    (issued : Event.issued cookie.packet ∈ execution.result.state.trace)
    (received : cookie.packet.id ∈ execution.result.state.receivedCookies) (persistent : cookie.disk = true),
SensitiveInformationInPersistentCookie (persistentCookieModel execution) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.actual_persistent_cookie_satisfies_539

theorem browser_storage_protected_check_requires_every_event_permitted : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ {policy events}
    (checked : checkEvents true policy events = .ok ()),
events.all (permitted policy) = true
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_check_requires_every_event_permitted

theorem browser_storage_protected_step_preserves_prior_permitted_events : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ {policy state command next}
    (prior : state.trace.all (permitted policy) = true)
    (actual : step true policy state command = .ok next),
next.trace.all (permitted policy) = true
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_step_preserves_prior_permitted_events

theorem browser_storage_protected_run_preserves_permitted_events : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (policy state commands)
    (prior : state.trace.all (permitted policy) = true),
(run true policy state commands).state.trace.all (permitted policy) = true
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_run_preserves_permitted_events

theorem browser_storage_protected_execution_has_only_permitted_events : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (repaired : execution.protect = true),
execution.result.state.trace.all (permitted execution.policy) = true
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_execution_has_only_permitted_events

theorem browser_storage_protected_execution_excludes_524 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (repaired : execution.protect = true),
¬ SensitiveInformationInReadableCache (cacheModel execution) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_execution_excludes_524

theorem browser_storage_protected_execution_excludes_525 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (repaired : execution.protect = true),
¬ InappropriateBrowserCachingPolicy (cachingPolicyModel execution) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_execution_excludes_525

theorem browser_storage_protected_execution_excludes_539 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (repaired : execution.protect = true),
¬ SensitiveInformationInPersistentCookie (persistentCookieModel execution) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_execution_excludes_539

theorem browser_storage_protected_execution_excludes_all_three : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (repaired : execution.protect = true),
¬ SensitiveInformationInReadableCache (cacheModel execution) () ∧
    ¬ InappropriateBrowserCachingPolicy (cachingPolicyModel execution) () ∧
    ¬ SensitiveInformationInPersistentCookie (persistentCookieModel execution) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_execution_excludes_all_three

theorem browser_storage_historical_readable_cache_satisfies_524 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (occurrence : Nat)
    (cache : Cache) (carrier : Carrier) (information : Nat) (reader : Reader)
    (committed : execution.result.state.trace[occurrence]? = some (.cacheStored cache))
    (present : carrier ∈ cache.payload) (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true)
    (knownReader : reader ∈ cache.readers) (outside : reader.sphere ≠ cache.intended)
    (accessible : reader.allowed = true),
SensitiveInformationInReadableCache (historicalCacheModel execution) occurrence
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.historical_readable_cache_satisfies_524

theorem browser_storage_historical_persistent_cookie_satisfies_539 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution) (occurrence : Nat)
    (cookie : Cookie) (carrier : Carrier) (information : Nat)
    (committed : execution.result.state.trace[occurrence]? = some (.cookieStored cookie))
    (present : carrier ∈ cookie.payload) (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true) (persistent : cookie.disk = true),
SensitiveInformationInPersistentCookie (historicalPersistentCookieModel execution) occurrence
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.historical_persistent_cookie_satisfies_539

theorem browser_storage_protected_execution_excludes_every_historical_524 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution)
    (repaired : execution.protect = true) (occurrence : Nat),
¬ SensitiveInformationInReadableCache (historicalCacheModel execution) occurrence
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_execution_excludes_every_historical_524

theorem browser_storage_protected_execution_excludes_every_historical_539 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution)
    (repaired : execution.protect = true) (occurrence : Nat),
¬ SensitiveInformationInPersistentCookie (historicalPersistentCookieModel execution) occurrence
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_execution_excludes_every_historical_539

theorem browser_storage_protected_execution_excludes_current_and_historical : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (execution : Execution)
    (repaired : execution.protect = true),
(¬ SensitiveInformationInReadableCache (cacheModel execution) () ∧
     ¬ InappropriateBrowserCachingPolicy (cachingPolicyModel execution) () ∧
     ¬ SensitiveInformationInPersistentCookie (persistentCookieModel execution) ()) ∧
    (∀ occurrence, ¬ SensitiveInformationInReadableCache (historicalCacheModel execution) occurrence ∧
      ¬ SensitiveInformationInPersistentCookie (historicalPersistentCookieModel execution) occurrence)
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.protected_execution_excludes_current_and_historical

theorem browser_storage_actual_cache_read_requires_its_bound_reader : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ {policy state resource actor cache next}
    (found : entry state (.cache resource) = .ok (.cache cache))
    (actual : rawRead policy state (.cache resource) actor = .ok next),
∃ reader, boundReader cache actor = .ok reader ∧ reader.allowed = true
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.actual_cache_read_requires_its_bound_reader

theorem browser_storage_first_error_preserves_state_and_stops : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (protect policy state command rest reason)
    (failed : step protect policy state command = .error reason),
run protect policy state (command :: rest) =
      ⟨{state with trace := state.trace ++ [.attempt command.operation,.failed reason]},.error reason⟩
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.first_error_preserves_state_and_stops

theorem browser_storage_every_result_appends_full_prior_history : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (operation request history),
(execute operation request history).2 = history ++ [⟨request.occurrence,summarize (operation request)⟩]
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageRuntime.every_result_appends_full_prior_history

theorem browser_storage_actual_sensitive_cache_is_524_without_completed_read : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in SensitiveInformationInReadableCache (cacheModel cacheRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.actual_sensitive_cache_is_524_without_completed_read

theorem browser_storage_actual_sealed_persistent_cookie_is_539_without_read_or_unauthorized_actor : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in SensitiveInformationInPersistentCookie (persistentCookieModel cookieRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.actual_sealed_persistent_cookie_is_539_without_read_or_unauthorized_actor

theorem browser_storage_actual_public_page_without_cache_or_reader_still_has_525 : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in InappropriateBrowserCachingPolicy (cachingPolicyModel omittedRun) () ∧
    omittedRun.result.state.entries = []
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.actual_public_page_without_cache_or_reader_still_has_525

theorem browser_storage_body_policy_does_not_substitute_for_the_actual_form_field : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in InappropriateBrowserCachingPolicy (cachingPolicyModel fieldRun) () ∧
    partPermitted fieldResponse ⟨.page,[.clear 42],permissive⟩ = true
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.body_policy_does_not_substitute_for_the_actual_form_field

theorem browser_storage_no_cache_and_no_store_have_different_actual_storage_effects : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false cacheRequest).state.entries.length = 1 ∧
    (evaluate false (request policy (pageCommands noStorePage))).state.entries = []
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.no_cache_and_no_store_have_different_actual_storage_effects

theorem browser_storage_no_cache_requires_real_revalidation_before_reuse : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request policy (pageCommands page ++ [.reuse 100 1]))).outcome = .error .revalidationRequired ∧
    (evaluate false (request policy (pageCommands page ++ [.revalidate 100 (some true),.reuse 100 1]))).outcome = .done
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.no_cache_requires_real_revalidation_before_reuse

theorem browser_storage_private_is_not_no_storage : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request policy (pageCommands privatePage))).state.entries.length = 1 ∧
    (evaluate false (request policy [.respond privatePage,.deliverPage 0,.cache 0 100 true false])).outcome = .error .privateCache
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.private_is_not_no_storage

theorem browser_storage_raw_carrier_read_and_information_recovery_are_distinct : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request policy (pageCommands sealedPage ++ [.read (.cache 100) 1,.recover (.cache 100) 1]))).state.trace.getLast? =
      some (.recovered (.cache 100) 1 []) ∧
    (evaluate false (request policy (pageCommands page ++ [.read (.cache 100) 1,.recover (.cache 100) 1]))).state.trace.getLast? =
      some (.recovered (.cache 100) 1 [777,42,43])
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.raw_carrier_read_and_information_recovery_are_distinct

theorem browser_storage_raw_recovery_does_not_require_unrelated_key_metadata : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request {policy with knownKeys := none}
      (pageCommands page ++ [.read (.cache 100) 1,.recover (.cache 100) 1]))).outcome = .done ∧
    (evaluate false (request {policy with knownKeys := none}
      (pageCommands sealedPage ++ [.read (.cache 100) 1,.recover (.cache 100) 1]))).outcome = .error .unknownKeys
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.raw_recovery_does_not_require_unrelated_key_metadata

theorem browser_storage_sealing_does_not_remove_sensitive_containment : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in DataProtectionProtocol.carries (.idealSealed 50 777) 777 ∧
    ¬ DataProtectionProtocol.recoverableWith [] 1 (.idealSealed 50 777) 777 ∧
    DataProtectionProtocol.recoverableWith [(1,50)] 1 (.idealSealed 50 777) 777
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.sealing_does_not_remove_sensitive_containment

theorem browser_storage_sealed_readable_cache_remains_524_with_no_recoverable_meaning : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in SensitiveInformationInReadableCache (cacheModel sealedRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.sealed_readable_cache_remains_524_with_no_recoverable_meaning

theorem browser_storage_a_setter_and_outgoing_header_alone_do_not_commit_disk : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request policy [.issue cookie])).state.entries = [] ∧
    (evaluate false (request {policy with transport := some false} (cookieCommands cookie))).state.entries = []
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.a_setter_and_outgoing_header_alone_do_not_commit_disk

theorem browser_storage_persistent_cookie_survives_actual_restart_but_session_cookie_does_not : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request policy (cookieCommands cookie ++ [.restart]))).state.entries = [.cookie storedCookie] ∧
    (evaluate false (request policy (cookieCommands sessionCookie ++ [.restart]))).state.entries = []
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.persistent_cookie_survives_actual_restart_but_session_cookie_does_not

theorem browser_storage_later_read_failure_preserves_the_real_persistent_cookie_and_stops : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in failedCookieRun.result.outcome = .error .unknownAccess ∧
    failedCookieRun.result.state.now = some 100 ∧
    SensitiveInformationInPersistentCookie (persistentCookieModel failedCookieRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.later_read_failure_preserves_the_real_persistent_cookie_and_stops

theorem browser_storage_cookie_max_age_precedence_and_actual_expiration : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in lifetime (some 100) (some [.maxAge 60,.expires 50]) = .ok (.persistent 160) ∧
    lifetime none (some [.maxAge 0,.expires 500]) = .ok .delete ∧
    lifetime (some 100) (some [.expires 50]) = .ok .delete ∧
    (evaluate false (request policy (cookieCommands cookie ++ [.clock 701,.restart]))).state.entries = []
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.cookie_max_age_precedence_and_actual_expiration

theorem browser_storage_negative_max_age_and_future_expires_use_their_actual_time_semantics : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in lifetime none (some [.maxAge (-1)]) = .ok .delete ∧
    lifetime (some 100) (some [.expires 200]) = .ok (.persistent 200) ∧
    lifetime none (some [.expires 200]) = .error .unknownClock
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.negative_max_age_and_future_expires_use_their_actual_time_semantics

theorem browser_storage_max_age_cache_reuse_observes_the_actual_clock : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate true (request policy (pageCommands {publicPage with headers := some [.maxAge 10]} ++ [.reuse 100 1]))).outcome = .done ∧
    (evaluate true (request policy (pageCommands {publicPage with headers := some [.maxAge 10]} ++ [.clock 111,.reuse 100 1]))).outcome = .error .expired
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.max_age_cache_reuse_observes_the_actual_clock

theorem browser_storage_known_omission_is_not_unknown_policy : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in policyExtent (some []) = .ok none ∧ policyExtent none = .error .unknownHeaders ∧
    (evaluate false (request policy [.respond {page with headers := none}])).outcome = .error .unknownHeaders
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.known_omission_is_not_unknown_policy

theorem browser_storage_unsupported_or_duplicate_metadata_is_never_defaulted : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in policyExtent (some [.noCache,.noCache]) = .error .ambiguousDirective ∧
    policyExtent (some [.maxAge 1,.maxAge 2]) = .error .ambiguousDirective ∧
    policyExtent (some [.privateCache,.publicCache,.noCache]) = .error .conflictingScope ∧
    policyExtent (some [.unsupported]) = .error .unsupportedPolicy ∧
    lifetime (some 100) (some [.maxAge 1,.maxAge 2]) = .error .ambiguousExpiration ∧
    lifetime (some 100) (some [.unsupported]) = .error .unsupportedExpiration
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.unsupported_or_duplicate_metadata_is_never_defaulted

theorem browser_storage_unknown_expiry_and_relevant_clock_are_retained_errors : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request policy [.issue {cookie with expiration := none}])).outcome = .error .unknownExpiration ∧
    (evaluate false (request {policy with now := none} [.issue cookie])).outcome = .error .unknownClock
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.unknown_expiry_and_relevant_clock_are_retained_errors

theorem browser_storage_protection_preserves_sensitive_cookie_deletion_without_clock_or_writer : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate true (request {cookieOnlyPolicy with now := none,capacity := none}
      (cookieCommands {cookie with expiration := some [.maxAge 0]}))).outcome = .done ∧
    (evaluate true (request {cookieOnlyPolicy with now := none,capacity := none}
      (cookieCommands {cookie with expiration := some [.maxAge 0]}))).state.entries = []
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.protection_preserves_sensitive_cookie_deletion_without_clock_or_writer

theorem browser_storage_protected_deletion_removes_the_existing_cookie_without_requiring_a_new_write : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate true (request {cookieOnlyPolicy with capacity := some 1}
      (cookieCommands publicCookie ++ [.issue {cookie with expiration := some [.maxAge 0]},
        .deliverCookie 3,.storeCookie 3 200]))).state.entries = [] ∧
    (evaluate true (request {cookieOnlyPolicy with capacity := some 1}
      (cookieCommands publicCookie ++ [.issue {cookie with expiration := some [.maxAge 0]},
        .deliverCookie 3,.storeCookie 3 200]))).outcome = .done
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.protected_deletion_removes_the_existing_cookie_without_requiring_a_new_write

theorem browser_storage_cookie_deletion_does_not_delete_the_browser_cache : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate true (request policy (pageCommands publicPage ++
      [.issue {cookie with expiration := some [.maxAge 0]},.deliverCookie 3,.storeCookie 3 100]))).state.entries.length = 1
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.cookie_deletion_does_not_delete_the_browser_cache

theorem browser_storage_cookie_persistence_needs_no_cache_policy_or_key_recovery_metadata : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request cookieOnlyPolicy (cookieCommands cookie))).state.entries = [.cookie storedCookie]
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.cookie_persistence_needs_no_cache_policy_or_key_recovery_metadata

theorem browser_storage_no_store_needs_no_cache_access_writer_clock_or_browser_default : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate true (request unrelatedPolicy (pageCommands noStorePage))).outcome = .done
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.no_store_needs_no_cache_access_writer_clock_or_browser_default

theorem browser_storage_explicit_no_cache_needs_no_browser_default_or_clock : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request {policy with browserDefault := none,now := none} (pageCommands page))).outcome = .done
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.explicit_no_cache_needs_no_browser_default_or_clock

theorem browser_storage_a_known_omission_requires_an_explicit_browser_default_before_caching : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request {policy with browserDefault := none} (pageCommands omittedPage))).outcome = .error .unknownBrowserDefault
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.a_known_omission_requires_an_explicit_browser_default_before_caching

theorem browser_storage_writer_failure_keeps_prior_real_cache_and_first_failure : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in partialRun.result.outcome = .error .writerFull ∧ partialRun.result.state.now = some 100 ∧
    SensitiveInformationInReadableCache (cacheModel partialRun) ()
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.writer_failure_keeps_prior_real_cache_and_first_failure

theorem browser_storage_missing_or_duplicate_actual_component_requirements_are_errors : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request {policy with requirements := some [((10,.page),permissive)]} [.respond page])).outcome = .error .unknownRequirement ∧
    (evaluate false (request {policy with requirements := some [((10,.page),permissive),((10,.page),permissive)]} [.respond page])).outcome = .error .ambiguousRequirement ∧
    (evaluate false (request policy [.respond {page with fields := [⟨1,.literal 42⟩,⟨1,.literal 43⟩]}])).outcome = .error .duplicateField
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.missing_or_duplicate_actual_component_requirements_are_errors

theorem browser_storage_unknown_actor_sphere_access_and_duplicate_actor_are_not_defaults : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request {policy with actors := none} (pageCommands page))).outcome = .error .unknownActors ∧
    (evaluate false (request {policy with spheres := none} (pageCommands page))).outcome = .error .unknownSphere ∧
    (evaluate false (request {policy with access := none} (pageCommands page))).outcome = .error .unknownAccess ∧
    (evaluate false (request {policy with actors := some [1,1]} (pageCommands page))).outcome = .error .duplicateActor
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.unknown_actor_sphere_access_and_duplicate_actor_are_not_defaults

theorem browser_storage_actual_cache_payload_is_not_the_original_response_payload : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in SensitiveInformationInReadableCache (cacheModel overwrittenRun) () ∧
    (overwrittenCache.response.parts.flatMap Part.payload) = [.clear 42,.clear 43]
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.actual_cache_payload_is_not_the_original_response_payload

theorem browser_storage_rewriting_a_cache_uses_actual_content_classification : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate true overwrittenRequest).outcome = .error .sensitiveOutsideCache ∧
    (evaluate false (request policy (overwrittenRequest.commands ++ [.read (.cache 100) 1]))).state.trace.getLast? =
      some (.read (.cache 100) 3 1 [.clear 777])
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.rewriting_a_cache_uses_actual_content_classification

theorem browser_storage_cache_access_cannot_bypass_the_actual_reader_roster : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate true (request {privatePolicy with
      access := some [((1,100),false),((2,100),true),((3,100),true)]}
      (pageCommands privatePage ++ [.read (.cache 100) 3]))).outcome = .error .unknownActor
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.cache_access_cannot_bypass_the_actual_reader_roster

theorem browser_storage_cookie_read_does_not_require_an_unrelated_cache_reader_roster : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in (evaluate false (request {cookieOnlyPolicy with access := some [((3,200),true)]}
      (cookieCommands cookie ++ [.read (.cookie 200) 3]))).outcome = .done
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.cookie_read_does_not_require_an_unrelated_cache_reader_roster

theorem browser_storage_cache_rewrite_clears_current_524_but_preserves_the_historical_occurrence : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ¬ SensitiveInformationInReadableCache (cacheModel clearedRun) () ∧
    SensitiveInformationInReadableCache (historicalCacheModel clearedRun) 5
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.cache_rewrite_clears_current_524_but_preserves_the_historical_occurrence

theorem browser_storage_cookie_delete_clears_current_539_but_preserves_the_historical_occurrence : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ¬ SensitiveInformationInPersistentCookie (persistentCookieModel deletedCookieRun) () ∧
    SensitiveInformationInPersistentCookie (historicalPersistentCookieModel deletedCookieRun) 5
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.cookie_delete_clears_current_539_but_preserves_the_historical_occurrence

theorem browser_storage_protection_preserves_all_finite_legal_scenarios : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (scenario : Legal),
(evaluate true (legalRequest scenario)).outcome = .done
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.protection_preserves_all_finite_legal_scenarios

theorem browser_storage_arbitrary_prior_audit_and_exact_ordered_errors_are_retained : (
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in ∀ (history),
(execute (evaluate false) partialRequest history).2 =
      history ++ [⟨90,⟨.error .writerFull,[
        .attempt .respond,.responded 2 3,.attempt .deliverPage,.receivedPage,.attempt .cache,.cacheStored 3 false,
        .attempt .issue,.issued .persistent,.attempt .deliverCookie,.receivedCookie,.attempt .storeCookie,.failed .writerFull]⟩⟩]
) :=
open CWE in open CWE.BrowserStorageRuntime hiding cookie in open CWE.BrowserStorageExamples in CWE.BrowserStorageExamples.arbitrary_prior_audit_and_exact_ordered_errors_are_retained

theorem case_525_policy_on_response_with_empty_cache : (
open CWE CWE.BrowserStorageRuntime CWE.BrowserStorageExamples in
  InappropriateBrowserCachingPolicy (cachingPolicyModel omittedRun) () ∧ ¬ SensitiveInformationInReadableCache (cacheModel omittedRun) ()
) :=
open CWE CWE.BrowserStorageRuntime CWE.BrowserStorageExamples in by
  obtain ⟨bad, empty⟩ := actual_public_page_without_cache_or_reader_still_has_525
  refine ⟨bad, ?_⟩
  rintro ⟨entry, _, _, _, _, used, _⟩
  have present := used.1
  rw [empty] at present
  exact List.not_mem_nil present

end VulnologyTests.Proofs.BrowserStorageExamples
