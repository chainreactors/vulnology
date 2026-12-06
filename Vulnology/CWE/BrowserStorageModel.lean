import Vulnology.CWE.InformationExposure

/-! Cache readability, page/form caching policy, and persistent-cookie content
are independent contracts. Unknown observations supply no positive evidence.
Carrier access is not decryption or a completed read. -/
namespace CWE

structure CachedInformation (Run Artifact Information Actor Sphere : Type) where
  content : InformationContent Run Artifact Information
  usedCache : Run → Artifact → Prop
  intendedSphere : Artifact → Sphere
  actorSphere : Artifact → Actor → Option Sphere
  readable : Run → Artifact → Actor → Prop

/-- CWE-524: the cache can be read outside its intended sphere. Neither a
completed read nor cleartext/recoverable meaning is an additional premise. -/
abbrev SensitiveInformationInReadableCache
    (m : CachedInformation Run Artifact Information Actor Sphere) (run : Run) : Prop :=
  ∃ artifact information actor sphere,
    m.content.SensitiveAt run artifact information ∧ m.usedCache run artifact ∧
    m.actorSphere artifact actor = some sphere ∧ sphere ≠ m.intendedSphere artifact ∧
    m.readable run artifact actor

inductive CachingPolicyUse (Extent : Type) where
  | omitted | applied (extent : Extent)
  deriving DecidableEq

structure BrowserCachingPolicy (Run Page Component Extent : Type) where
  inScope : Run → Prop
  actualPage : Run → Page → Prop
  associated : Page → Component → Prop
  usedPolicy : Run → Page → Component → CachingPolicyUse Extent → Prop
  appropriate : Page → Component → Extent → Prop

/-- CWE-525's body concerns policy for every page and associated form field;
it does not require sensitive content, a cache write, or an outside reader. -/
abbrev InappropriateBrowserCachingPolicy
    (m : BrowserCachingPolicy Run Page Component Extent) (run : Run) : Prop :=
  ∃ page component policy, m.inScope run ∧ m.actualPage run page ∧
    m.associated page component ∧ m.usedPolicy run page component policy ∧
    match policy with
    | .omitted => True
    | .applied extent => ¬ m.appropriate page component extent

structure PersistentCookieInformation (Run Cookie Information : Type) where
  content : InformationContent Run Cookie Information
  usedCookie : Run → Cookie → Prop
  persistent : Run → Cookie → Prop

/-- CWE-539: actual persistent sensitive cookie use. Encryption, transport,
access control, cookie flags and successful reads remain independent facts. -/
abbrev SensitiveInformationInPersistentCookie
    (m : PersistentCookieInformation Run Cookie Information) (run : Run) : Prop :=
  ∃ cookie information, m.content.SensitiveAt run cookie information ∧
    m.usedCookie run cookie ∧ m.persistent run cookie

end CWE
