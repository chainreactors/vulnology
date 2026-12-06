import Vulnology.CWE.CertificateProtocol

/-! A continued-certificate execution fixture. Certificate identity and
revocation statuses reuse the existing certificate protocol. Snapshots and
session references are approved host inputs for these actual occurrences;
none of them are mutable network claims. No PKI/CRL/OCSP transport is modeled. -/
namespace CWE.ContinuingRevocationProtocol

open CertificateProtocol

structure ContinuedRequest where
  initialSnapshot : CertificateProtocol.Request
  revocationSnapshot : CertificateProtocol.Request
  currentSnapshot : CertificateProtocol.Request
  initialSession : Nat
  currentSession : Nat
  privileged : Bool
  requested : Bool
  protectedBefore : Nat
  deriving DecidableEq

structure CheckResult where
  initialCheck : Option Bool
  checkedCertificate : Option Certificate
  checkedSnapshot : Option CertificateProtocol.Request
  laterCheck : Option Bool
  admitted : Bool
  protectedAfter : Nat
  deriving DecidableEq

abbrev Operation := ContinuedRequest → CheckResult

/-- A result for another certificate or reference snapshot is retained in the
raw result, but is not a performed check of THIS certificate/current context. -/
def effectiveLaterCheck (request : ContinuedRequest) (result : CheckResult) : Option Bool :=
  if result.checkedCertificate = some request.currentSnapshot.leaf ∧
      result.checkedSnapshot = some request.currentSnapshot then result.laterCheck else none

def sameUse (request : ContinuedRequest) : Prop :=
  request.initialSession = request.currentSession ∧
    request.initialSnapshot.leaf = request.currentSnapshot.leaf ∧
    request.initialSnapshot.now < request.currentSnapshot.now

instance (request : ContinuedRequest) : Decidable (sameUse request) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def permit (request : ContinuedRequest) (initial later : Option Bool) : Bool :=
  request.requested && request.privileged && decide (sameUse request) &&
    initial == some true && later == some true

/-- The fixture's privileged operation changes protected state. A returned
permission/success flag without this effect is not an executed operation. -/
def finish (request : ContinuedRequest) (initial : Option Bool) (certificate : Option Certificate)
    (snapshot : Option CertificateProtocol.Request) (later : Option Bool) (performed : Bool) : CheckResult :=
  ⟨initial, certificate, snapshot, later, performed,
    if performed then request.protectedBefore + 1 else request.protectedBefore⟩

/-- A verdict bound to the approved current view may come from a synchronized
revocation subscription/cache. Soundness requires its explicit correctness
premise; receiving a Boolean alone is not proof of freshness or validity. -/
def fromCurrentView (request : ContinuedRequest) (verdict : Bool) : CheckResult :=
  let initial := some (decide (revocationValid request.initialSnapshot request.initialSnapshot.leaf))
  let later := some verdict
  finish request initial (some request.currentSnapshot.leaf) (some request.currentSnapshot) later (permit request initial later)

def repaired (request : ContinuedRequest) : CheckResult :=
  fromCurrentView request (decide (revocationValid request.currentSnapshot request.currentSnapshot.leaf))

def cached (request : ContinuedRequest) : CheckResult :=
  let initial := some (decide (revocationValid request.initialSnapshot request.initialSnapshot.leaf))
  finish request initial none none none (permit request initial initial)

def oldSnapshot (request : ContinuedRequest) : CheckResult :=
  let initial := some (decide (revocationValid request.initialSnapshot request.initialSnapshot.leaf))
  let old := some (decide (revocationValid request.initialSnapshot request.currentSnapshot.leaf))
  finish request initial (some request.currentSnapshot.leaf) (some request.initialSnapshot) old (permit request initial old)

def wrongCertificate (request : ContinuedRequest) : CheckResult :=
  let initial := some (decide (revocationValid request.initialSnapshot request.initialSnapshot.leaf))
  let other := { request.currentSnapshot.leaf with serial := request.currentSnapshot.leaf.serial + 1 }
  let later := some (decide (revocationValid request.currentSnapshot other))
  finish request initial (some other) (some request.currentSnapshot) later (permit request initial later)

def otherIssuer (request : ContinuedRequest) : CheckResult :=
  let initial := some (decide (revocationValid request.initialSnapshot request.initialSnapshot.leaf))
  let other := { request.currentSnapshot.leaf with issuer := request.currentSnapshot.leaf.issuer + 1 }
  let later := some (decide (revocationValid request.currentSnapshot other))
  finish request initial (some other) (some request.currentSnapshot) later (permit request initial later)

def ignoredRejection (request : ContinuedRequest) : CheckResult :=
  let result := repaired request
  finish request result.initialCheck result.checkedCertificate result.checkedSnapshot result.laterCheck
    (permit request result.initialCheck result.initialCheck)

/-- Relabelling an old verdict as current does not make it correct. -/
def relabelledCache (request : ContinuedRequest) : CheckResult :=
  let result := cached request
  { result with
    checkedCertificate := some request.currentSnapshot.leaf
    checkedSnapshot := some request.currentSnapshot
    laterCheck := result.initialCheck }

def blocked (request : ContinuedRequest) : CheckResult :=
  let result := cached request
  { result with admitted := false, protectedAfter := request.protectedBefore }

end CWE.ContinuingRevocationProtocol
