import Vulnology.CWE.CertificateChainModel
import Vulnology.CWE.CertificateRevocationModel

/-! An executable approved certificate snapshot. Identity names, keys and hosts
use natural identifiers, not an X.509/DNS parser. `signatureVerified` and
`signingKey` are outputs of the approved signature verifier, not self-reported
certificate fields. Trust anchors, compromise/revocation snapshots and time are
independent host inputs bound to this request. -/
namespace CWE.CertificateProtocol

structure Certificate where
  serial : Nat
  subject : Nat
  publicKey : Nat
  issuer : Nat
  signingKey : Nat
  signatureVerified : Bool
  isCA : Bool
  extensionsOK : Bool
  host : Nat
  notBefore : Nat
  notAfter : Nat
  deriving DecidableEq

structure Request where
  leaf : Certificate
  issuers : List Certificate
  trustAnchors : List (Nat × Nat)
  compromisedKeys : List Nat
  host : Nat
  now : Nat
  revoked : List (Nat × Nat)
  revocationComplete : Bool
  allowUnknown : Bool
  deriving DecidableEq

def status (request : Request) (certificate : Certificate) : CertificateRevocationStatus :=
  if (certificate.issuer, certificate.serial) ∈ request.revoked then .revoked
  else if request.revocationComplete then .good else .unknown

def revocationValid (request : Request) (certificate : Certificate) : Prop :=
  (status request certificate).Acceptable (request.allowUnknown = true)

instance (request : Request) (certificate : Certificate) : Decidable (revocationValid request certificate) :=
  inferInstanceAs (Decidable ((status request certificate).Acceptable (request.allowUnknown = true)))

def trust : CertificateTrust Request Certificate where
  signedBy := fun _ certificate issuer => certificate.signatureVerified = true ∧
    certificate.signingKey = issuer.publicKey ∧ certificate.issuer = issuer.subject
  selfSigned := fun _ certificate => certificate.signatureVerified = true ∧
    certificate.signingKey = certificate.publicKey
  issuerEligible := fun request certificate => certificate.isCA = true ∧ certificate.extensionsOK = true ∧
    certificate.notBefore ≤ request.now ∧ request.now ≤ certificate.notAfter ∧ revocationValid request certificate
  rootTrusted := fun request certificate =>
    (certificate.publicKey, certificate.subject) ∈ request.trustAnchors ∧
      certificate.publicKey ∉ request.compromisedKeys

instance (request : Request) (certificate issuer : Certificate) : Decidable (trust.signedBy request certificate issuer) :=
  inferInstanceAs (Decidable (certificate.signatureVerified = true ∧ certificate.signingKey = issuer.publicKey ∧
    certificate.issuer = issuer.subject))

instance (request : Request) (certificate : Certificate) : Decidable (trust.selfSigned request certificate) :=
  inferInstanceAs (Decidable (certificate.signatureVerified = true ∧ certificate.signingKey = certificate.publicKey))

instance (request : Request) (certificate : Certificate) : Decidable (trust.issuerEligible request certificate) :=
  inferInstanceAs (Decidable (certificate.isCA = true ∧ certificate.extensionsOK = true ∧
    certificate.notBefore ≤ request.now ∧ request.now ≤ certificate.notAfter ∧ revocationValid request certificate))

instance (request : Request) (certificate : Certificate) : Decidable (trust.rootTrusted request certificate) :=
  inferInstanceAs (Decidable ((certificate.publicKey, certificate.subject) ∈ request.trustAnchors ∧
    certificate.publicKey ∉ request.compromisedKeys))

def pathDecidable (request : Request) (certificate : Certificate) :
    (issuers : List Certificate) → Decidable (trust.ValidPath request certificate issuers)
  | [] => inferInstanceAs (Decidable (trust.rootTrusted request certificate))
  | issuer :: rest =>
    letI := pathDecidable request issuer rest
    inferInstanceAs (Decidable (¬ trust.selfSigned request certificate ∧ trust.signedBy request certificate issuer ∧
      trust.issuerEligible request issuer ∧ trust.ValidPath request issuer rest))

instance (request : Request) (certificate : Certificate) (issuers : List Certificate) :
    Decidable (trust.ValidPath request certificate issuers) := pathDecidable request certificate issuers

def valid (request : Request) : Prop :=
  trust.ValidPath request request.leaf request.issuers ∧ request.leaf.host = request.host ∧
    request.leaf.notBefore ≤ request.now ∧ request.now ≤ request.leaf.notAfter ∧
      revocationValid request request.leaf

instance (request : Request) : Decidable (valid request) := by unfold valid; infer_instance

structure Results where
  chain : Option Bool
  host : Option Bool
  expiration : Option Bool
  revocation : Option Bool
  certificate : Option Bool
  deriving DecidableEq

def assemble (request : Request) (chain host expiration revocation : Option Bool) : Results :=
  ⟨chain, host, expiration, revocation,
    some (decide (chain = some true ∧ host = some true ∧ request.leaf.notBefore ≤ request.now ∧
      expiration = some true ∧ revocation = some true))⟩

def repaired (request : Request) : Results :=
  assemble request
    (some (decide (trust.ValidPath request request.leaf request.issuers)))
    (some (decide (request.leaf.host = request.host)))
    (some (decide (request.now ≤ request.leaf.notAfter)))
    (some (decide (revocationValid request request.leaf)))

theorem repaired_certificate (request) : (repaired request).certificate = some (decide (valid request)) := by
  simp [repaired, assemble, valid]

def skipChain (request : Request) : Results :=
  let checked := repaired request
  assemble request (some true) checked.host checked.expiration checked.revocation

def skipHost (request : Request) : Results :=
  let checked := repaired request
  assemble request checked.chain (some true) checked.expiration checked.revocation

def skipExpiration (request : Request) : Results :=
  let checked := repaired request
  assemble request checked.chain checked.host (some true) checked.revocation

def skipRevocation (request : Request) : Results :=
  let checked := repaired request
  assemble request checked.chain checked.host checked.expiration (some true)

def firstLinkOnly (request : Request) : Results :=
  let checked := repaired request
  let chain := some (match request.issuers with
    | [] => decide (trust.rootTrusted request request.leaf)
    | issuer :: _ => decide (trust.signedBy request request.leaf issuer ∧ trust.issuerEligible request issuer))
  assemble request chain checked.host checked.expiration checked.revocation

def strictExpiration (request : Request) : Results :=
  let checked := repaired request
  assemble request checked.chain checked.host (some (decide (request.now < request.leaf.notAfter))) checked.revocation

def wrongRevocationSubject (request : Request) : Results :=
  let checked := repaired request
  let other := { request.leaf with serial := request.leaf.serial + 1 }
  assemble request checked.chain checked.host checked.expiration (some (decide (revocationValid request other)))

end CWE.CertificateProtocol
