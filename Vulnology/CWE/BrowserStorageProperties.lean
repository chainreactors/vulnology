import Vulnology.CWE.BrowserStorageModel
import Vulnology.Mod.InformationExposureRuntime
import Vulnology.CWE.DataCarrierOperations
import Vulnology.CWE.CookieSecurityProtocol
import Vulnology.CWE.BrowserStorageInterpretation

namespace CWE.BrowserStorageRuntime

theorem rendered_part_retains_actual_component {policy version source requirements representation input part}
    (actual : renderPart policy version source requirements representation input = .ok part) :
    part.component = input.1 := by
  cases requirement : lookup .unknownRequirement .ambiguousRequirement (source.id,input.1) requirements with
  | error reason => simp [renderPart,requirement,bind,Except.bind] at actual
  | ok approved =>
      cases rendered : render policy version source.values input.2 with
      | error reason => simp [renderPart,requirement,rendered,bind,Except.bind,Functor.map,Except.map] at actual
      | ok values =>
          simp only [renderPart,requirement,rendered,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
          cases actual
          rfl

theorem rendered_parts_preserve_every_component (policy : Policy) (version : Nat) (source : PageSource)
    (requirements : List ((Nat × Component) × Requirement)) (representation : Representation)
    (inputs : List (Component × InformationExposureRuntime.Expr)) (parts : List Part)
    (actual : inputs.mapM (renderPart policy version source requirements representation) = .ok parts) :
    parts.map Part.component = inputs.map Prod.fst := by
  induction inputs generalizing parts with
  | nil => simp at actual; cases actual; rfl
  | cons first rest ih =>
      cases head : renderPart policy version source requirements representation first with
      | error reason => simp [List.mapM_cons,head,bind,Except.bind] at actual
      | ok part =>
          cases tail : rest.mapM (renderPart policy version source requirements representation) with
          | error reason => simp [List.mapM_cons,head,tail,bind,Except.bind,Functor.map,Except.map] at actual
          | ok remaining =>
              simp only [List.mapM_cons,head,tail,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
              cases actual
              simp [rendered_part_retains_actual_component head,ih remaining tail]

theorem response_contains_the_page_and_all_actual_associated_fields {policy version source result}
    (actual : response policy version source = .ok result) :
    result.parts.map Part.component = Component.page :: source.fields.map (fun field => Component.field field.id) := by
  cases extent : policyExtent source.headers with
  | error reason => simp [response,extent,bind,Except.bind] at actual
  | ok selected =>
      cases representation : require .unknownRepresentation source.representation with
      | error reason => simp [response,extent,representation,bind,Except.bind] at actual
      | ok choice =>
          cases requirements : require .unknownRequirement policy.requirements with
          | error reason => simp [response,extent,representation,requirements,bind,Except.bind] at actual
          | ok approved =>
              cases checked : validateFields source with
              | error reason => simp [response,extent,representation,requirements,checked,bind,Except.bind] at actual
              | ok checkedUnit =>
                  cases checkedUnit
                  let components := (Component.page,source.body) :: source.fields.map (fun field => (Component.field field.id,field.expression))
                  cases rendered : components.mapM (renderPart policy version source approved choice) with
                  | error reason =>
                      simp only [response,extent,representation,requirements,checked,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
                      change (do let parts ← components.mapM (renderPart policy version source approved choice)
                                 pure (Response.mk version source.id parts selected)) = .ok result at actual
                      simp [rendered,bind,Except.bind,Functor.map,Except.map] at actual
                  | ok parts =>
                      simp only [response,extent,representation,requirements,checked,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
                      change (do let parts ← components.mapM (renderPart policy version source approved choice)
                                 pure (Response.mk version source.id parts selected)) = .ok result at actual
                      simp only [rendered,bind,Except.bind,pure,Except.pure] at actual
                      cases actual
                      simpa [components,List.map_map,Function.comp_def] using
                        rendered_parts_preserve_every_component policy version source approved choice components parts rendered


theorem sensitive_carrier_is_detected {policy payload carrier information}
    (present : carrier ∈ payload) (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify policy information = .ok true) : sensitivePayload policy payload = true := by
  apply List.any_eq_true.mpr
  refine ⟨carrier,present,?_⟩
  have same := (DataProtectionProtocol.carries_iff_information carrier information).mp contains
  simp [same,sensitive]

theorem actual_readable_cache_satisfies_524 (execution : Execution) (cache : Cache)
    (carrier : Carrier) (information : Nat) (reader : Reader)
    (stored : cacheProduced execution cache) (present : carrier ∈ cache.payload)
    (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true)
    (knownReader : reader ∈ cache.readers) (outside : reader.sphere ≠ cache.intended)
    (accessible : reader.allowed = true) : SensitiveInformationInReadableCache (cacheModel execution) () := by
  exact ⟨cache,information,reader,reader.sphere,⟨True.intro,stored,⟨carrier,present,contains⟩,sensitive⟩,stored,
    by simp [cacheModel,knownReader],outside,stored,knownReader,accessible⟩

theorem actual_omitted_page_policy_satisfies_525 (execution : Execution) (response : Response) (part : Part)
    (present : response ∈ execution.result.state.responses)
    (emitted : Event.responded response ∈ execution.result.state.trace)
    (associated : part ∈ response.parts) (omitted : response.policy = none) :
    InappropriateBrowserCachingPolicy (cachingPolicyModel execution) () := by
  exact ⟨response,part,.omitted,True.intro,⟨present,emitted⟩,associated,
    by simp [cachingPolicyModel,policyUse,omitted],True.intro⟩

theorem actual_inappropriate_component_policy_satisfies_525 (execution : Execution) (response : Response) (part : Part) (extent : Extent)
    (present : response ∈ execution.result.state.responses)
    (emitted : Event.responded response ∈ execution.result.state.trace)
    (associated : part ∈ response.parts) (applied : response.policy = some extent)
    (inadequate : adequate part.requirement extent = false) :
    InappropriateBrowserCachingPolicy (cachingPolicyModel execution) () := by
  refine ⟨response,part,.applied extent,True.intro,⟨present,emitted⟩,associated,?_,?_⟩
  · simp [cachingPolicyModel,policyUse,applied]
  · change ¬ adequate part.requirement extent = true
    simp [inadequate]

theorem actual_persistent_cookie_satisfies_539 (execution : Execution) (cookie : Cookie)
    (carrier : Carrier) (information : Nat)
    (stored : cookieProduced execution cookie) (present : carrier ∈ cookie.payload)
    (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true)
    (issued : Event.issued cookie.packet ∈ execution.result.state.trace)
    (received : cookie.packet.id ∈ execution.result.state.receivedCookies) (persistent : cookie.disk = true) :
    SensitiveInformationInPersistentCookie (persistentCookieModel execution) () := by
  exact ⟨cookie,information,⟨True.intro,stored,⟨carrier,present,contains⟩,sensitive⟩,⟨issued,received⟩,stored,persistent⟩

theorem protected_check_requires_every_event_permitted {policy events}
    (checked : checkEvents true policy events = .ok ()) : events.all (permitted policy) = true := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
      by_cases allowed : permitted policy event = true
      · have checkedRest : checkEvents true policy rest = .ok () := by simpa [checkEvents,allowed] using checked
        simpa [allowed] using ih checkedRest
      · have denied : permitted policy event = false := Bool.eq_false_iff.mpr allowed
        cases event <;> simp [checkEvents,denied] at checked

theorem protected_step_preserves_prior_permitted_events {policy state command next}
    (prior : state.trace.all (permitted policy) = true)
    (actual : step true policy state command = .ok next) : next.trace.all (permitted policy) = true := by
  cases performed : perform true policy state command with
  | error reason => simp [step,performed,bind,Except.bind] at actual
  | ok staged =>
      cases checked : checkEvents true policy staged.trace with
      | error reason => simp [step,performed,checked,bind,Except.bind,Functor.map,Except.map] at actual
      | ok resultUnit =>
          cases resultUnit
          simp only [step,performed,checked,bind,Except.bind,pure,Except.pure,Functor.map,Except.map] at actual
          cases actual
          simp [List.all_append,prior,permitted,protected_check_requires_every_event_permitted checked]

theorem protected_run_preserves_permitted_events (policy state commands)
    (prior : state.trace.all (permitted policy) = true) :
    (run true policy state commands).state.trace.all (permitted policy) = true := by
  induction commands generalizing state with
  | nil => exact prior
  | cons command rest ih =>
      cases actual : step true policy state command with
      | error reason => simp [run,actual,List.all_append,permitted,prior]
      | ok next => simpa [run,actual] using ih next (protected_step_preserves_prior_permitted_events prior actual)

theorem protected_execution_has_only_permitted_events (execution : Execution) (repaired : execution.protect = true) :
    execution.result.state.trace.all (permitted execution.policy) = true := by
  have actual : evaluate true execution.request = execution.result := by simpa [repaired] using execution.actual
  rw [← actual]
  have bound := execution.policyBound
  simp only [evaluate,bound]
  exact protected_run_preserves_permitted_events execution.policy (initial execution.policy) execution.request.commands rfl

theorem protected_execution_excludes_524 (execution : Execution) (repaired : execution.protect = true) :
    ¬ SensitiveInformationInReadableCache (cacheModel execution) () := by
  rintro ⟨cache,information,reader,sphere,⟨_,stored,⟨carrier,present,contains⟩,sensitive⟩,_,known,outside,_,member,allowed⟩
  have same : reader.sphere = sphere := by simpa [cacheModel,member] using known
  have outside : reader.sphere ≠ cache.intended := by simpa [same] using outside
  have readable : outsideReadable cache = true :=
    List.any_eq_true.mpr ⟨reader,member,by simp [allowed,outside]⟩
  have payload := sensitive_carrier_is_detected present contains sensitive
  have event : Event.cacheStored cache ∈ execution.result.state.trace := stored.2
  have checked := List.all_eq_true.mp (protected_execution_has_only_permitted_events execution repaired) (.cacheStored cache) event
  simp [permitted,unsafeCache,payload,readable] at checked

theorem protected_execution_excludes_525 (execution : Execution) (repaired : execution.protect = true) :
    ¬ InappropriateBrowserCachingPolicy (cachingPolicyModel execution) () := by
  rintro ⟨response,part,policy,_,⟨_,emitted⟩,member,chosen,bad⟩
  have checked := List.all_eq_true.mp (protected_execution_has_only_permitted_events execution repaired) (.responded response) emitted
  have good := List.all_eq_true.mp checked part member
  change policy = policyUse response.policy at chosen
  subst policy
  cases applied : response.policy with
  | none => simp [partPermitted,applied] at good
  | some extent =>
      have inadequate : ¬ adequate part.requirement extent = true := by
        simpa [policyUse,applied,cachingPolicyModel] using bad
      exact inadequate (by simpa [partPermitted,applied] using good)

theorem protected_execution_excludes_539 (execution : Execution) (repaired : execution.protect = true) :
    ¬ SensitiveInformationInPersistentCookie (persistentCookieModel execution) () := by
  rintro ⟨cookie,information,⟨_,_,⟨carrier,present,contains⟩,sensitive⟩,_,⟨_,event⟩,persistent⟩
  have payload := sensitive_carrier_is_detected present contains sensitive
  have checked := List.all_eq_true.mp (protected_execution_has_only_permitted_events execution repaired) (.cookieStored cookie) event
  simp [permitted,unsafeCookie,persistent,payload] at checked

theorem protected_execution_excludes_all_three (execution : Execution) (repaired : execution.protect = true) :
    ¬ SensitiveInformationInReadableCache (cacheModel execution) () ∧
    ¬ InappropriateBrowserCachingPolicy (cachingPolicyModel execution) () ∧
    ¬ SensitiveInformationInPersistentCookie (persistentCookieModel execution) () :=
  ⟨protected_execution_excludes_524 execution repaired,protected_execution_excludes_525 execution repaired,
    protected_execution_excludes_539 execution repaired⟩

theorem historical_readable_cache_satisfies_524 (execution : Execution) (occurrence : Nat)
    (cache : Cache) (carrier : Carrier) (information : Nat) (reader : Reader)
    (committed : execution.result.state.trace[occurrence]? = some (.cacheStored cache))
    (present : carrier ∈ cache.payload) (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true)
    (knownReader : reader ∈ cache.readers) (outside : reader.sphere ≠ cache.intended)
    (accessible : reader.allowed = true) :
    SensitiveInformationInReadableCache (historicalCacheModel execution) occurrence := by
  exact ⟨cache,information,reader,reader.sphere,⟨True.intro,committed,⟨carrier,present,contains⟩,sensitive⟩,committed,
    by simp [historicalCacheModel,cacheModel,knownReader],outside,committed,knownReader,accessible⟩

theorem historical_persistent_cookie_satisfies_539 (execution : Execution) (occurrence : Nat)
    (cookie : Cookie) (carrier : Carrier) (information : Nat)
    (committed : execution.result.state.trace[occurrence]? = some (.cookieStored cookie))
    (present : carrier ∈ cookie.payload) (contains : DataProtectionProtocol.carries carrier information)
    (sensitive : classify execution.policy information = .ok true) (persistent : cookie.disk = true) :
    SensitiveInformationInPersistentCookie (historicalPersistentCookieModel execution) occurrence := by
  exact ⟨cookie,information,⟨True.intro,committed,⟨carrier,present,contains⟩,sensitive⟩,committed,committed,persistent⟩

theorem protected_execution_excludes_every_historical_524 (execution : Execution)
    (repaired : execution.protect = true) (occurrence : Nat) :
    ¬ SensitiveInformationInReadableCache (historicalCacheModel execution) occurrence := by
  rintro ⟨cache,information,reader,sphere,⟨_,committed,⟨carrier,present,contains⟩,sensitive⟩,_,known,outside,_,member,allowed⟩
  have same : reader.sphere = sphere := by simpa [historicalCacheModel,cacheModel,member] using known
  have outside : reader.sphere ≠ cache.intended := by simpa [historicalCacheModel,cacheModel,same] using outside
  have readable : outsideReadable cache = true :=
    List.any_eq_true.mpr ⟨reader,member,by simp [allowed,outside]⟩
  have payload := sensitive_carrier_is_detected present contains sensitive
  have event : Event.cacheStored cache ∈ execution.result.state.trace := List.mem_of_getElem? committed
  have checked := List.all_eq_true.mp (protected_execution_has_only_permitted_events execution repaired) (.cacheStored cache) event
  simp [permitted,unsafeCache,payload,readable] at checked

theorem protected_execution_excludes_every_historical_539 (execution : Execution)
    (repaired : execution.protect = true) (occurrence : Nat) :
    ¬ SensitiveInformationInPersistentCookie (historicalPersistentCookieModel execution) occurrence := by
  rintro ⟨cookie,information,⟨_,committed,⟨carrier,present,contains⟩,sensitive⟩,_,_,persistent⟩
  have payload := sensitive_carrier_is_detected present contains sensitive
  have event : Event.cookieStored cookie ∈ execution.result.state.trace := List.mem_of_getElem? committed
  have checked := List.all_eq_true.mp (protected_execution_has_only_permitted_events execution repaired) (.cookieStored cookie) event
  simp [permitted,unsafeCookie,persistent,payload] at checked

theorem protected_execution_excludes_current_and_historical (execution : Execution)
    (repaired : execution.protect = true) :
    (¬ SensitiveInformationInReadableCache (cacheModel execution) () ∧
     ¬ InappropriateBrowserCachingPolicy (cachingPolicyModel execution) () ∧
     ¬ SensitiveInformationInPersistentCookie (persistentCookieModel execution) ()) ∧
    (∀ occurrence, ¬ SensitiveInformationInReadableCache (historicalCacheModel execution) occurrence ∧
      ¬ SensitiveInformationInPersistentCookie (historicalPersistentCookieModel execution) occurrence) :=
  ⟨protected_execution_excludes_all_three execution repaired,fun occurrence =>
    ⟨protected_execution_excludes_every_historical_524 execution repaired occurrence,
     protected_execution_excludes_every_historical_539 execution repaired occurrence⟩⟩

theorem actual_cache_read_requires_its_bound_reader {policy state resource actor cache next}
    (found : entry state (.cache resource) = .ok (.cache cache))
    (actual : rawRead policy state (.cache resource) actor = .ok next) :
    ∃ reader, boundReader cache actor = .ok reader ∧ reader.allowed = true := by
  cases reader : boundReader cache actor with
  | error reason => simp [rawRead,found,reader,bind,Except.bind,Functor.map,Except.map] at actual
  | ok approved =>
      cases allowed : approved.allowed with
      | false => simp [rawRead,found,reader,allowed,bind,Except.bind,Functor.map,Except.map,pure,Except.pure] at actual
      | true => exact ⟨approved,rfl,allowed⟩

theorem first_error_preserves_state_and_stops (protect policy state command rest reason)
    (failed : step protect policy state command = .error reason) :
    run protect policy state (command :: rest) =
      ⟨{state with trace := state.trace ++ [.attempt command.operation,.failed reason]},.error reason⟩ := by simp [run,failed]

theorem every_result_appends_full_prior_history (operation request history) :
    (execute operation request history).2 = history ++ [⟨request.occurrence,summarize (operation request)⟩] := rfl

end CWE.BrowserStorageRuntime
