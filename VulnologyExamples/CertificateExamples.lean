import Vulnology.CWE.CertificateProtocol
import Vulnology.CWE.CertificateHostModel
import Vulnology.CWE.CertificateExpirationModel

namespace CWE.CertificateExamples

open CertificateProtocol

abbrev site (run : Request → Results) (field : Results → Option Bool) : ValidationSite Request where
  inScope := fun _ => True
  received := fun _ => True
  mustValidate := fun _ => True
  check := fun request => field (run request)

abbrev general (run : Request → Results) : CertificateValidation Request Certificate where
  site := site run Results.certificate
  certificate := Request.leaf
  valid := fun request certificate => valid { request with leaf := certificate }

abbrev chain (run : Request → Results) : CertificateChainValidation Request Certificate where
  site := site run Results.chain
  leaf := Request.leaf
  issuers := Request.issuers
  trust := trust

abbrev host (run : Request → Results) : CertificateHostValidation Request Certificate Nat where
  site := site run Results.host
  certificate := Request.leaf
  host := Request.host
  communicating := fun _ => True
  associated := fun _ certificate peer => certificate.host = peer

abbrev expiration (run : Request → Results) : CertificateExpiration Request Certificate Nat where
  site := site run Results.expiration
  certificate := Request.leaf
  now := Request.now
  notAfter := fun _ => Certificate.notAfter

abbrev revocation (run : Request → Results) : CertificateRevocation Request Certificate where
  site := site run Results.revocation
  certificate := Request.leaf
  status := status
  unknownAllowed := fun request => request.allowUnknown = true

theorem repaired_general_correct (request) : (general repaired).validation.Correct request := by
  change Decision.Correct (valid request) ((repaired request).certificate)
  rw [repaired_certificate]
  exact Decision.correct_decide _

theorem repaired_chain_correct (request) : (chain repaired).validation.validation.Correct request :=
  Decision.correct_decide (trust.ValidPath request request.leaf request.issuers)

theorem repaired_host_correct (request) : (host repaired).validation.validation.Correct request :=
  Decision.correct_decide (request.leaf.host = request.host)

theorem repaired_expiration_correct (request) : (expiration repaired).validation.validation.Correct request :=
  Decision.correct_decide (request.now ≤ request.leaf.notAfter)

theorem repaired_revocation_correct (request) : (revocation repaired).validation.validation.Correct request :=
  Decision.correct_decide (revocationValid request request.leaf)

theorem repaired_excludes_295 (request) : ¬ ImproperCertificateValidation (general repaired) request :=
  correctCertificateValidation_excludes_improperCertificateValidation (repaired_general_correct request)

theorem repaired_excludes_296 (request) : ¬ ImproperCertificateTrustChain (chain repaired) request :=
  correctCertificateValidation_excludes_improperCertificateValidation (repaired_chain_correct request)

theorem repaired_excludes_297 (request) : ¬ ImproperCertificateHostValidation (host repaired) request :=
  fun h => correctCertificateValidation_excludes_improperCertificateValidation (repaired_host_correct request) h.2

theorem repaired_excludes_298 (request) : ¬ ImproperCertificateExpiration (expiration repaired) request :=
  correctCertificateValidation_excludes_improperCertificateValidation (repaired_expiration_correct request)

theorem repaired_excludes_299 (request) : ¬ ImproperCertificateRevocation (revocation repaired) request :=
  correctCertificateValidation_excludes_improperCertificateValidation (repaired_revocation_correct request)

abbrev root : Certificate :=
  ⟨3, 9, 103, 9, 103, true, true, true, 42, 0, 100⟩

abbrev intermediate : Certificate :=
  { root with serial := 2, subject := 8, publicKey := 102 }

abbrev leaf : Certificate :=
  { root with
    serial := 1
    subject := 7
    publicKey := 101
    issuer := 8
    signingKey := 102
    isCA := false
    notBefore := 10
    notAfter := 30 }

abbrev authentic : Request :=
  ⟨leaf, [intermediate, root], [(103, 9)], [], 42, 20, [], true, false⟩

abbrev mismatched : Request := { authentic with host := 43 }
abbrev expired : Request := { authentic with now := 31 }
abbrev revoked : Request := { authentic with revoked := [(8, 1)] }
abbrev compromised : Request := { authentic with compromisedKeys := [103] }
abbrev brokenUpperLink : Request :=
  { authentic with issuers := [{ intermediate with signatureVerified := false }, root] }
abbrev selfSignedIntermediate : Request :=
  { authentic with issuers := [{ intermediate with issuer := 8, signingKey := 102 }, root] }
abbrev invalidCA : Request :=
  { authentic with issuers := [{ intermediate with isCA := false }, root] }
abbrev invalidExtensions : Request :=
  { authentic with issuers := [{ intermediate with extensionsOK := false }, root] }
abbrev expiredIntermediate : Request :=
  { authentic with issuers := [{ intermediate with notAfter := 19 }, root] }
abbrev revokedIntermediate : Request := { authentic with revoked := [(9, 2)] }
abbrev wrongRootParty : Request :=
  { authentic with issuers := [{ intermediate with issuer := 77 }, { root with subject := 77 }] }

theorem authentic_accepted : (repaired authentic).certificate = some true := rfl

theorem missing_chain (request) :
    ImproperCertificateTrustChain (chain (fun _ => ⟨none, none, none, none, none⟩)) request :=
  ⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩

theorem missing_general_check (request) :
    ImproperCertificateValidation (general (fun _ => ⟨none, none, none, none, none⟩)) request :=
  ⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩

theorem missing_host_check (request) :
    ImproperCertificateHostValidation (host (fun _ => ⟨none, none, none, none, none⟩)) request :=
  ⟨trivial, ⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩

theorem missing_expiration_check (request) :
    ImproperCertificateExpiration (expiration (fun _ => ⟨none, none, none, none, none⟩)) request :=
  ⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩

theorem missing_revocation_check (request) :
    ImproperCertificateRevocation (revocation (fun _ => ⟨none, none, none, none, none⟩)) request :=
  ⟨⟨trivial, trivial, trivial⟩, Decision.absent_not_correct _⟩

def rejectCertificate (request : Request) : Results := { repaired request with certificate := some false }

theorem incorrect_rejection_is_295 : ImproperCertificateValidation (general rejectCertificate) authentic := by decide

theorem skipped_host_is_297 : ImproperCertificateHostValidation (host skipHost) mismatched := by decide
theorem skipped_host_is_295 : ImproperCertificateValidation (general skipHost) mismatched := by decide
theorem skipped_expiry_is_298 : ImproperCertificateExpiration (expiration skipExpiration) expired := by decide
theorem skipped_revocation_is_299 : ImproperCertificateRevocation (revocation skipRevocation) revoked := by decide
theorem skipped_chain_is_296 : ImproperCertificateTrustChain (chain skipChain) brokenUpperLink := by decide
theorem first_link_is_not_complete : ImproperCertificateTrustChain (chain firstLinkOnly) brokenUpperLink := by decide
theorem strict_expiry_is_incorrect :
    ImproperCertificateExpiration (expiration strictExpiration) { authentic with now := 30 } := by decide
theorem another_certificate_revocation_is_incorrect :
    ImproperCertificateRevocation (revocation wrongRevocationSubject) revoked := by decide

theorem mismatched_host_has_valid_chain : (repaired mismatched).chain = some true := rfl
theorem mismatched_host_rejected : (repaired mismatched).certificate = some false := rfl
theorem expired_rejected : (repaired expired).certificate = some false := rfl
theorem revoked_rejected : (repaired revoked).certificate = some false := rfl
theorem intermediate_self_signature_rejected : (repaired selfSignedIntermediate).chain = some false := rfl
theorem every_intermediate_checked : (repaired brokenUpperLink).chain = some false := rfl
theorem non_ca_issuer_rejected : (repaired invalidCA).chain = some false := rfl
theorem invalid_extensions_rejected : (repaired invalidExtensions).chain = some false := rfl
theorem expired_intermediate_rejected : (repaired expiredIntermediate).chain = some false := rfl
theorem revoked_intermediate_rejected : (repaired revokedIntermediate).chain = some false := rfl
theorem compromised_anchor_rejected : (repaired compromised).chain = some false := rfl
theorem wrong_party_anchor_rejected : (repaired wrongRootParty).chain = some false := rfl

theorem terminal_self_signature_allowed : trust.selfSigned authentic root ∧ trust.rootTrusted authentic root := by decide
theorem explicitly_pinned_leaf_allowed :
    (repaired { authentic with issuers := [], trustAnchors := [(101, 7)] }).certificate = some true := rfl
theorem expiry_boundary_inclusive : (repaired { authentic with now := 30 }).expiration = some true := rfl
theorem not_yet_valid_is_separate :
    (repaired { authentic with now := 9 }).expiration = some true ∧
      (repaired { authentic with now := 9 }).certificate = some false := ⟨rfl, rfl⟩
theorem revocation_bound_to_issuer :
    (repaired { authentic with revoked := [(999, 1)] }).revocation = some true := rfl
theorem unknown_denied_by_strict_policy :
    (repaired { authentic with revocationComplete := false }).revocation = some false := rfl
theorem unknown_allowed_only_by_policy :
    (repaired { authentic with revocationComplete := false, allowUnknown := true }).revocation = some true := rfl
theorem known_revocation_never_becomes_unknown :
    (repaired { revoked with revocationComplete := false, allowUnknown := true }).revocation = some false := rfl

theorem noncommunicating_host_not_297 (run request) :
    ¬ ImproperCertificateHostValidation { host run with communicating := fun _ => False } request := fun h => h.1

theorem outside_scope_no_295 (run request) :
    ¬ ImproperCertificateValidation
      { general run with site := { site run Results.certificate with inScope := fun _ => False } } request :=
  fun h => h.1.1

theorem unreceived_no_295 (run request) :
    ¬ ImproperCertificateValidation
      { general run with site := { site run Results.certificate with received := fun _ => False } } request :=
  fun h => h.1.2.1

theorem optional_check_no_295 (run request) :
    ¬ ImproperCertificateValidation
      { general run with site := { site run Results.certificate with mustValidate := fun _ => False } } request :=
  fun h => h.1.2.2

end CWE.CertificateExamples
