import Vulnology.Mod.BrowserStorageRuntime

namespace CWE.BrowserStorageExamples
open BrowserStorageRuntime

def permissive : Requirement := ⟨true,true,false,600⟩
def restricted : Requirement := ⟨false,false,true,0⟩
def noCache : Extent := ⟨true,true,.revalidate⟩
def noStore : Extent := ⟨false,true,.revalidate⟩
def policy : Policy where
  sensitivity := some [(777,true),(42,false),(43,false)]
  requirements := some [((10,.page),permissive),((10,.field 1),permissive)]
  actors := some [1,2]
  spheres := some [(1,99),(2,7)]
  intended := some [(100,7),(101,7)]
  access := some [((1,100),true),((2,100),true),((1,101),true),((2,101),true),((1,200),true)]
  browserDefault := some ⟨true,true,.fresh 60⟩
  transport := some true
  knownKeys := some []
  now := some 100
  capacity := some 10

def page : PageSource := ⟨10,[(1,777),(2,42)],.append (.field 1) (.field 2),
  [⟨1,.literal 43⟩],some [.noCache],some .clear⟩
def publicPage : PageSource := {page with body := .literal 42}
def sealedPage : PageSource := {page with representation := some (.idealSealed 50)}
def omittedPage : PageSource := {publicPage with headers := some []}
def privatePage : PageSource := {page with headers := some [.privateCache,.noCache]}
def noStorePage : PageSource := {page with headers := some [.noStore]}
def attributes : Attributes := ⟨true,true,some .strict⟩
def context : BrowserStorageRuntime.Context := ⟨30,true,[.strict,.lax]⟩
def cookie : CookieSource := ⟨20,21,context,[(1,777)],.field 1,some attributes,
  some [.maxAge 600],some (.idealSealed 50)⟩
def publicCookie : CookieSource := {cookie with expression := .literal 42}
def sessionCookie : CookieSource := {cookie with expiration := some []}
def request (approved : Policy) (commands : List Command) : Request := ⟨90,some approved,commands⟩
def execution (protect : Bool) (approved : Policy) (commands : List Command) : Execution :=
  ⟨protect,request approved commands,approved,evaluate protect (request approved commands),rfl,rfl⟩
def pageCommands (source : PageSource) : List Command := [.respond source,.deliverPage 0,.cache 0 100 false false]
def cookieCommands (source : CookieSource) : List Command := [.issue source,.deliverCookie 0,.storeCookie 0 200]
def response : Response := ⟨0,10,[⟨.page,[.clear 777,.clear 42],permissive⟩,
  ⟨.field 1,[.clear 43],permissive⟩],some noCache⟩
def storedCache : Cache := ⟨⟨100,2,[.clear 777,.clear 42,.clear 43]⟩,response,7,
  [⟨1,99,true⟩,⟨2,7,true⟩],false,noCache,none,false⟩
def packet : Packet := ⟨0,⟨20,21,30,777,some attributes⟩,.idealSealed 50 777,.persistent 700⟩
def storedCookie : Cookie := ⟨⟨200,2,[.idealSealed 50 777]⟩,packet,true,some 700⟩
def cacheRun : Execution := execution false policy (pageCommands page)
def cookieRun : Execution := execution false policy (cookieCommands cookie)
def cacheRequest : Request := request policy (pageCommands page)
def cookieRequest : Request := request policy (cookieCommands cookie)
def policyRequest : Request := request policy [.respond omittedPage]

theorem actual_sensitive_cache_is_524_without_completed_read :
    SensitiveInformationInReadableCache (cacheModel cacheRun) () := by
  apply actual_readable_cache_satisfies_524 cacheRun storedCache (.clear 777) 777 ⟨1,99,true⟩
  all_goals decide

theorem actual_sealed_persistent_cookie_is_539_without_read_or_unauthorized_actor :
    SensitiveInformationInPersistentCookie (persistentCookieModel cookieRun) () := by
  apply actual_persistent_cookie_satisfies_539 cookieRun storedCookie (.idealSealed 50 777) 777
  all_goals decide

def omittedResponse : Response := ⟨0,10,[⟨.page,[.clear 42],permissive⟩,
  ⟨.field 1,[.clear 43],permissive⟩],none⟩
def omittedRun : Execution := execution false policy [.respond omittedPage]

theorem actual_public_page_without_cache_or_reader_still_has_525 :
    InappropriateBrowserCachingPolicy (cachingPolicyModel omittedRun) () ∧
    omittedRun.result.state.entries = [] := by
  constructor
  · apply actual_omitted_page_policy_satisfies_525 omittedRun omittedResponse ⟨.page,[.clear 42],permissive⟩
    all_goals decide
  · rfl

def fieldPolicy : Policy := {policy with requirements := some [((10,.page),permissive),((10,.field 1),restricted)]}
def fieldRun : Execution := execution false fieldPolicy [.respond publicPage]
def fieldResponse : Response := ⟨0,10,[⟨.page,[.clear 42],permissive⟩,
  ⟨.field 1,[.clear 43],restricted⟩],some noCache⟩

theorem body_policy_does_not_substitute_for_the_actual_form_field :
    InappropriateBrowserCachingPolicy (cachingPolicyModel fieldRun) () ∧
    partPermitted fieldResponse ⟨.page,[.clear 42],permissive⟩ = true := by
  constructor
  · apply actual_inappropriate_component_policy_satisfies_525 fieldRun fieldResponse ⟨.field 1,[.clear 43],restricted⟩ noCache
    all_goals decide
  · rfl

theorem no_cache_and_no_store_have_different_actual_storage_effects :
    (evaluate false cacheRequest).state.entries.length = 1 ∧
    (evaluate false (request policy (pageCommands noStorePage))).state.entries = [] := by decide

theorem no_cache_requires_real_revalidation_before_reuse :
    (evaluate false (request policy (pageCommands page ++ [.reuse 100 1]))).outcome = .error .revalidationRequired ∧
    (evaluate false (request policy (pageCommands page ++ [.revalidate 100 (some true),.reuse 100 1]))).outcome = .done := by decide

theorem private_is_not_no_storage :
    (evaluate false (request policy (pageCommands privatePage))).state.entries.length = 1 ∧
    (evaluate false (request policy [.respond privatePage,.deliverPage 0,.cache 0 100 true false])).outcome = .error .privateCache := by decide

theorem raw_carrier_read_and_information_recovery_are_distinct :
    (evaluate false (request policy (pageCommands sealedPage ++ [.read (.cache 100) 1,.recover (.cache 100) 1]))).state.trace.getLast? =
      some (.recovered (.cache 100) 1 []) ∧
    (evaluate false (request policy (pageCommands page ++ [.read (.cache 100) 1,.recover (.cache 100) 1]))).state.trace.getLast? =
      some (.recovered (.cache 100) 1 [777,42,43]) := by decide

theorem raw_recovery_does_not_require_unrelated_key_metadata :
    (evaluate false (request {policy with knownKeys := none}
      (pageCommands page ++ [.read (.cache 100) 1,.recover (.cache 100) 1]))).outcome = .done ∧
    (evaluate false (request {policy with knownKeys := none}
      (pageCommands sealedPage ++ [.read (.cache 100) 1,.recover (.cache 100) 1]))).outcome = .error .unknownKeys := by decide

theorem sealing_does_not_remove_sensitive_containment :
    DataProtectionProtocol.carries (.idealSealed 50 777) 777 ∧
    ¬ DataProtectionProtocol.recoverableWith [] 1 (.idealSealed 50 777) 777 ∧
    DataProtectionProtocol.recoverableWith [(1,50)] 1 (.idealSealed 50 777) 777 := by decide

def sealedResponse : Response := {response with parts :=
  [⟨.page,[.idealSealed 50 777,.idealSealed 50 42],permissive⟩,
   ⟨.field 1,[.idealSealed 50 43],permissive⟩]}
def sealedCache : Cache := {storedCache with payload := [.idealSealed 50 777,.idealSealed 50 42,.idealSealed 50 43],response := sealedResponse}
def sealedRun : Execution := execution false policy (pageCommands sealedPage)

theorem sealed_readable_cache_remains_524_with_no_recoverable_meaning :
    SensitiveInformationInReadableCache (cacheModel sealedRun) () := by
  apply actual_readable_cache_satisfies_524 sealedRun sealedCache (.idealSealed 50 777) 777 ⟨1,99,true⟩
  all_goals decide

theorem a_setter_and_outgoing_header_alone_do_not_commit_disk :
    (evaluate false (request policy [.issue cookie])).state.entries = [] ∧
    (evaluate false (request {policy with transport := some false} (cookieCommands cookie))).state.entries = [] := by decide

theorem persistent_cookie_survives_actual_restart_but_session_cookie_does_not :
    (evaluate false (request policy (cookieCommands cookie ++ [.restart]))).state.entries = [.cookie storedCookie] ∧
    (evaluate false (request policy (cookieCommands sessionCookie ++ [.restart]))).state.entries = [] := by decide

def failedCookieRun : Execution := execution false {policy with access := none}
  (cookieCommands cookie ++ [.restart,.read (.cookie 200) 1,.clock 900])

theorem later_read_failure_preserves_the_real_persistent_cookie_and_stops :
    failedCookieRun.result.outcome = .error .unknownAccess ∧
    failedCookieRun.result.state.now = some 100 ∧
    SensitiveInformationInPersistentCookie (persistentCookieModel failedCookieRun) () := by
  refine ⟨by decide,by decide,?_⟩
  apply actual_persistent_cookie_satisfies_539 failedCookieRun storedCookie (.idealSealed 50 777) 777
  all_goals decide

theorem cookie_max_age_precedence_and_actual_expiration :
    lifetime (some 100) (some [.maxAge 60,.expires 50]) = .ok (.persistent 160) ∧
    lifetime none (some [.maxAge 0,.expires 500]) = .ok .delete ∧
    lifetime (some 100) (some [.expires 50]) = .ok .delete ∧
    (evaluate false (request policy (cookieCommands cookie ++ [.clock 701,.restart]))).state.entries = [] := by decide

theorem negative_max_age_and_future_expires_use_their_actual_time_semantics :
    lifetime none (some [.maxAge (-1)]) = .ok .delete ∧
    lifetime (some 100) (some [.expires 200]) = .ok (.persistent 200) ∧
    lifetime none (some [.expires 200]) = .error .unknownClock := by decide

theorem max_age_cache_reuse_observes_the_actual_clock :
    (evaluate true (request policy (pageCommands {publicPage with headers := some [.maxAge 10]} ++ [.reuse 100 1]))).outcome = .done ∧
    (evaluate true (request policy (pageCommands {publicPage with headers := some [.maxAge 10]} ++ [.clock 111,.reuse 100 1]))).outcome = .error .expired := by decide

theorem known_omission_is_not_unknown_policy :
    policyExtent (some []) = .ok none ∧ policyExtent none = .error .unknownHeaders ∧
    (evaluate false (request policy [.respond {page with headers := none}])).outcome = .error .unknownHeaders := by decide

theorem unsupported_or_duplicate_metadata_is_never_defaulted :
    policyExtent (some [.noCache,.noCache]) = .error .ambiguousDirective ∧
    policyExtent (some [.maxAge 1,.maxAge 2]) = .error .ambiguousDirective ∧
    policyExtent (some [.privateCache,.publicCache,.noCache]) = .error .conflictingScope ∧
    policyExtent (some [.unsupported]) = .error .unsupportedPolicy ∧
    lifetime (some 100) (some [.maxAge 1,.maxAge 2]) = .error .ambiguousExpiration ∧
    lifetime (some 100) (some [.unsupported]) = .error .unsupportedExpiration := by decide

theorem unknown_expiry_and_relevant_clock_are_retained_errors :
    (evaluate false (request policy [.issue {cookie with expiration := none}])).outcome = .error .unknownExpiration ∧
    (evaluate false (request {policy with now := none} [.issue cookie])).outcome = .error .unknownClock := by decide

def cookieOnlyPolicy : Policy := {policy with
  requirements := none
  actors := none
  spheres := none
  intended := none
  access := none
  browserDefault := none
  knownKeys := none}
def unrelatedPolicy : Policy := {policy with
  actors := none
  spheres := none
  intended := none
  access := none
  browserDefault := none
  knownKeys := none
  now := none
  capacity := none}

theorem protection_preserves_sensitive_cookie_deletion_without_clock_or_writer :
    (evaluate true (request {cookieOnlyPolicy with now := none,capacity := none}
      (cookieCommands {cookie with expiration := some [.maxAge 0]}))).outcome = .done ∧
    (evaluate true (request {cookieOnlyPolicy with now := none,capacity := none}
      (cookieCommands {cookie with expiration := some [.maxAge 0]}))).state.entries = [] := by decide

theorem protected_deletion_removes_the_existing_cookie_without_requiring_a_new_write :
    (evaluate true (request {cookieOnlyPolicy with capacity := some 1}
      (cookieCommands publicCookie ++ [.issue {cookie with expiration := some [.maxAge 0]},
        .deliverCookie 3,.storeCookie 3 200]))).state.entries = [] ∧
    (evaluate true (request {cookieOnlyPolicy with capacity := some 1}
      (cookieCommands publicCookie ++ [.issue {cookie with expiration := some [.maxAge 0]},
        .deliverCookie 3,.storeCookie 3 200]))).outcome = .done := by decide

theorem cookie_deletion_does_not_delete_the_browser_cache :
    (evaluate true (request policy (pageCommands publicPage ++
      [.issue {cookie with expiration := some [.maxAge 0]},.deliverCookie 3,.storeCookie 3 100]))).state.entries.length = 1 := by decide

theorem cookie_persistence_needs_no_cache_policy_or_key_recovery_metadata :
    (evaluate false (request cookieOnlyPolicy (cookieCommands cookie))).state.entries = [.cookie storedCookie] := by decide

theorem no_store_needs_no_cache_access_writer_clock_or_browser_default :
    (evaluate true (request unrelatedPolicy (pageCommands noStorePage))).outcome = .done := by decide

theorem explicit_no_cache_needs_no_browser_default_or_clock :
    (evaluate false (request {policy with browserDefault := none,now := none} (pageCommands page))).outcome = .done := by decide

theorem a_known_omission_requires_an_explicit_browser_default_before_caching :
    (evaluate false (request {policy with browserDefault := none} (pageCommands omittedPage))).outcome = .error .unknownBrowserDefault := by decide

def partialRequest : Request := request {policy with capacity := some 1}
  (pageCommands page ++ [.issue publicCookie,.deliverCookie 3,.storeCookie 3 200,.clock 900])
def partialRun : Execution := ⟨false,partialRequest,{policy with capacity := some 1},evaluate false partialRequest,rfl,rfl⟩

theorem writer_failure_keeps_prior_real_cache_and_first_failure :
    partialRun.result.outcome = .error .writerFull ∧ partialRun.result.state.now = some 100 ∧
    SensitiveInformationInReadableCache (cacheModel partialRun) () := by
  refine ⟨by decide,by decide,?_⟩
  apply actual_readable_cache_satisfies_524 partialRun storedCache (.clear 777) 777 ⟨1,99,true⟩
  all_goals decide

theorem missing_or_duplicate_actual_component_requirements_are_errors :
    (evaluate false (request {policy with requirements := some [((10,.page),permissive)]} [.respond page])).outcome = .error .unknownRequirement ∧
    (evaluate false (request {policy with requirements := some [((10,.page),permissive),((10,.page),permissive)]} [.respond page])).outcome = .error .ambiguousRequirement ∧
    (evaluate false (request policy [.respond {page with fields := [⟨1,.literal 42⟩,⟨1,.literal 43⟩]}])).outcome = .error .duplicateField := by decide

theorem unknown_actor_sphere_access_and_duplicate_actor_are_not_defaults :
    (evaluate false (request {policy with actors := none} (pageCommands page))).outcome = .error .unknownActors ∧
    (evaluate false (request {policy with spheres := none} (pageCommands page))).outcome = .error .unknownSphere ∧
    (evaluate false (request {policy with access := none} (pageCommands page))).outcome = .error .unknownAccess ∧
    (evaluate false (request {policy with actors := some [1,1]} (pageCommands page))).outcome = .error .duplicateActor := by decide

def overwrittenRequest : Request := request policy (pageCommands publicPage ++ [.writeCache 100 [] (.literal 777) (some .clear)])
def overwrittenResponse : Response := {response with parts := [⟨.page,[.clear 42],permissive⟩,⟨.field 1,[.clear 43],permissive⟩]}
def overwrittenCache : Cache := {storedCache with version := 3,payload := [.clear 777],response := overwrittenResponse}
def overwrittenRun : Execution := ⟨false,overwrittenRequest,policy,evaluate false overwrittenRequest,rfl,rfl⟩

theorem actual_cache_payload_is_not_the_original_response_payload :
    SensitiveInformationInReadableCache (cacheModel overwrittenRun) () ∧
    (overwrittenCache.response.parts.flatMap Part.payload) = [.clear 42,.clear 43] := by
  constructor
  · apply actual_readable_cache_satisfies_524 overwrittenRun overwrittenCache (.clear 777) 777 ⟨1,99,true⟩
    all_goals decide
  · rfl

theorem rewriting_a_cache_uses_actual_content_classification :
    (evaluate true overwrittenRequest).outcome = .error .sensitiveOutsideCache ∧
    (evaluate false (request policy (overwrittenRequest.commands ++ [.read (.cache 100) 1]))).state.trace.getLast? =
      some (.read (.cache 100) 3 1 [.clear 777]) := by decide

def privatePolicy : Policy := {policy with access := some [((1,100),false),((2,100),true)]}
theorem cache_access_cannot_bypass_the_actual_reader_roster :
    (evaluate true (request {privatePolicy with
      access := some [((1,100),false),((2,100),true),((3,100),true)]}
      (pageCommands privatePage ++ [.read (.cache 100) 3]))).outcome = .error .unknownActor := by decide

theorem cookie_read_does_not_require_an_unrelated_cache_reader_roster :
    (evaluate false (request {cookieOnlyPolicy with access := some [((3,200),true)]}
      (cookieCommands cookie ++ [.read (.cookie 200) 3]))).outcome = .done := by decide

def clearedRequest : Request := request policy (pageCommands page ++ [.writeCache 100 [] (.literal 42) (some .clear)])
def clearedCache : Cache := {storedCache with version := 3,payload := [.clear 42]}
def clearedRun : Execution := ⟨false,clearedRequest,policy,evaluate false clearedRequest,rfl,rfl⟩

theorem cache_rewrite_clears_current_524_but_preserves_the_historical_occurrence :
    ¬ SensitiveInformationInReadableCache (cacheModel clearedRun) () ∧
    SensitiveInformationInReadableCache (historicalCacheModel clearedRun) 5 := by
  constructor
  · rintro ⟨cache,information,reader,sphere,⟨_,stored,⟨carrier,present,contains⟩,sensitive⟩,_⟩
    have entries : clearedRun.result.state.entries = [.cache clearedCache] := by decide
    have same : cache = clearedCache := by simpa [cacheProduced,entries] using stored.1
    subst cache
    have value : carrier = .clear 42 := by simpa [clearedCache] using present
    subst carrier
    have same : information = 42 := by
      simpa [DataProtectionProtocol.Carrier.information] using
        ((DataProtectionProtocol.carries_iff_information (.clear 42) information).mp contains).symm
    subst information
    have classified : classify clearedRun.policy 42 = .ok false := by decide
    change classify clearedRun.policy 42 = .ok true at sensitive
    rw [classified] at sensitive
    contradiction
  · apply historical_readable_cache_satisfies_524 clearedRun 5 storedCache (.clear 777) 777 ⟨1,99,true⟩
    all_goals decide

def deletedCookieRequest : Request := request policy (cookieCommands cookie ++
  [.issue {cookie with expiration := some [.maxAge 0]},.deliverCookie 3,.storeCookie 3 200])
def deletedCookieRun : Execution := ⟨false,deletedCookieRequest,policy,evaluate false deletedCookieRequest,rfl,rfl⟩

theorem cookie_delete_clears_current_539_but_preserves_the_historical_occurrence :
    ¬ SensitiveInformationInPersistentCookie (persistentCookieModel deletedCookieRun) () ∧
    SensitiveInformationInPersistentCookie (historicalPersistentCookieModel deletedCookieRun) 5 := by
  constructor
  · rintro ⟨cookie,information,⟨_,stored,_⟩,_⟩
    have entries : deletedCookieRun.result.state.entries = [] := by decide
    have current := stored.1
    simp [entries] at current
  · apply historical_persistent_cookie_satisfies_539 deletedCookieRun 5 storedCookie (.idealSealed 50 777) 777
    all_goals decide

inductive Legal where
  | publicCache | privateSensitiveCache | revalidatedCache | noStore | sessionSensitiveCookie
  | publicPersistentCookie | deletedCookie | expiredCookie | noCacheWithoutClock
  deriving DecidableEq

def legalRequest : Legal → Request
  | .publicCache => request policy (pageCommands publicPage)
  | .privateSensitiveCache => request privatePolicy (pageCommands privatePage ++ [.read (.cache 100) 2])
  | .revalidatedCache => request policy (pageCommands publicPage ++ [.revalidate 100 (some true),.reuse 100 1])
  | .noStore => request unrelatedPolicy (pageCommands noStorePage)
  | .sessionSensitiveCookie => request cookieOnlyPolicy (cookieCommands sessionCookie)
  | .publicPersistentCookie => request cookieOnlyPolicy (cookieCommands publicCookie ++ [.restart])
  | .deletedCookie => request {cookieOnlyPolicy with now := none,capacity := none} (cookieCommands {cookie with expiration := some [.maxAge 0]})
  | .expiredCookie => request cookieOnlyPolicy (cookieCommands publicCookie ++ [.clock 701,.restart])
  | .noCacheWithoutClock => request {policy with now := none,browserDefault := none} (pageCommands publicPage)

theorem protection_preserves_all_finite_legal_scenarios (scenario : Legal) :
    (evaluate true (legalRequest scenario)).outcome = .done := by cases scenario <;> decide

theorem arbitrary_prior_audit_and_exact_ordered_errors_are_retained (history) :
    (execute (evaluate false) partialRequest history).2 =
      history ++ [⟨90,⟨.error .writerFull,[
        .attempt .respond,.responded 2 3,.attempt .deliverPage,.receivedPage,.attempt .cache,.cacheStored 3 false,
        .attempt .issue,.issued .persistent,.attempt .deliverCookie,.receivedCookie,.attempt .storeCookie,.failed .writerFull]⟩⟩] := rfl

end CWE.BrowserStorageExamples
