import Vulnology.CWE.BrowserStorageModel
import Vulnology.Mod.InformationExposureRuntime
import Vulnology.CWE.DataCarrierOperations
import Vulnology.CWE.CookieSecurityProtocol
import Vulnology.CWE.BrowserStorageRuntime

/-! Views require a bound execution and the same actual current stored snapshot
plus its committed event. Neither headers nor storage-kind labels supply an
entry. Historical events alone cannot make a deleted entry currently readable. -/
namespace CWE.BrowserStorageRuntime

structure Execution where
  protect : Bool
  request : Request
  policy : Policy
  result : Result
  policyBound : request.policy = some policy
  actual : evaluate protect request = result

def cacheProduced (execution : Execution) (cache : Cache) : Prop :=
  Entry.cache cache ∈ execution.result.state.entries ∧ Event.cacheStored cache ∈ execution.result.state.trace

def cookieProduced (execution : Execution) (cookie : Cookie) : Prop :=
  Entry.cookie cookie ∈ execution.result.state.entries ∧ Event.cookieStored cookie ∈ execution.result.state.trace

instance (execution cache) : Decidable (cacheProduced execution cache) :=
  inferInstanceAs (Decidable (Entry.cache cache ∈ execution.result.state.entries ∧
    Event.cacheStored cache ∈ execution.result.state.trace))

instance (execution cookie) : Decidable (cookieProduced execution cookie) :=
  inferInstanceAs (Decidable (Entry.cookie cookie ∈ execution.result.state.entries ∧
    Event.cookieStored cookie ∈ execution.result.state.trace))

def cacheModel (execution : Execution) : CachedInformation Unit Cache Nat Reader Nat where
  content := {
    inScope := fun _ => True
    produced := fun _ => cacheProduced execution
    contains := fun cache information => ∃ carrier ∈ cache.payload, DataProtectionProtocol.carries carrier information
    sensitive := fun information => classify execution.policy information = .ok true }
  usedCache := fun _ => cacheProduced execution
  intendedSphere := Cache.intended
  actorSphere := fun cache reader => if reader ∈ cache.readers then some reader.sphere else none
  readable := fun _ cache reader => cacheProduced execution cache ∧ reader ∈ cache.readers ∧ reader.allowed = true

def policyUse : Option Extent → CachingPolicyUse Extent
  | none => .omitted | some extent => .applied extent

def cachingPolicyModel (execution : Execution) : BrowserCachingPolicy Unit Response Part Extent where
  inScope := fun _ => True
  actualPage := fun _ response => response ∈ execution.result.state.responses ∧ Event.responded response ∈ execution.result.state.trace
  associated := fun response part => part ∈ response.parts
  usedPolicy := fun _ response _ policy => policy = policyUse response.policy
  appropriate := fun _ part extent => adequate part.requirement extent = true

def persistentCookieModel (execution : Execution) : PersistentCookieInformation Unit Cookie Nat where
  content := {
    inScope := fun _ => True
    produced := fun _ => cookieProduced execution
    contains := fun cookie information => ∃ carrier ∈ cookie.payload, DataProtectionProtocol.carries carrier information
    sensitive := fun information => classify execution.policy information = .ok true }
  usedCookie := fun _ cookie => Event.issued cookie.packet ∈ execution.result.state.trace ∧
    cookie.packet.id ∈ execution.result.state.receivedCookies
  persistent := fun _ cookie => cookieProduced execution cookie ∧ cookie.disk = true

/-- The occurrence is the position of an actual committed event in the full
trace. This is readability at that store, never current readability after a
later overwrite, deletion, expiry or restart. The snapshot includes its own
version, payload and verified reader roster. -/
def historicalCacheModel (execution : Execution) : CachedInformation Nat Cache Nat Reader Nat where
  content := {
    inScope := fun _ => True
    produced := fun occurrence cache => execution.result.state.trace[occurrence]? = some (.cacheStored cache)
    contains := (cacheModel execution).content.contains
    sensitive := (cacheModel execution).content.sensitive }
  usedCache := fun occurrence cache => execution.result.state.trace[occurrence]? = some (.cacheStored cache)
  intendedSphere := (cacheModel execution).intendedSphere
  actorSphere := (cacheModel execution).actorSphere
  readable := fun occurrence cache reader =>
    execution.result.state.trace[occurrence]? = some (.cacheStored cache) ∧
    reader ∈ cache.readers ∧ reader.allowed = true

/-- A historical jar commit has already passed the real issue/receipt/store
transitions. Its disk bit describes persistence at that occurrence; no later
delete can erase the stored-event evidence, or make the deleted cookie current. -/
def historicalPersistentCookieModel (execution : Execution) : PersistentCookieInformation Nat Cookie Nat where
  content := {
    inScope := fun _ => True
    produced := fun occurrence cookie => execution.result.state.trace[occurrence]? = some (.cookieStored cookie)
    contains := (persistentCookieModel execution).content.contains
    sensitive := (persistentCookieModel execution).content.sensitive }
  usedCookie := fun occurrence cookie => execution.result.state.trace[occurrence]? = some (.cookieStored cookie)
  persistent := fun occurrence cookie =>
    execution.result.state.trace[occurrence]? = some (.cookieStored cookie) ∧ cookie.disk = true

end CWE.BrowserStorageRuntime
