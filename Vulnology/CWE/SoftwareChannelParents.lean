import Vulnology.CWE.CWE291IpAuthentication
import Vulnology.CWE.EndpointRestriction
import Vulnology.CWE.CertificateChainModel
import Vulnology.Mod.CallerSpecification
import Vulnology.CWE.CertificateHostModel
import Vulnology.CWE.CWE302AssumedImmutableAuthentication
import Vulnology.CWE.UntrustedSecurityInputModel
import Vulnology.CWE.AuthenticationStepModel
import Vulnology.CWE.AuthDnsModel
import Vulnology.CWE.CookieSecurityModel
import Vulnology.CWE.DataProtectionModel
import Vulnology.CWE.CookieOperation
import Vulnology.CWE.ExternalIdentityModel
import Vulnology.Theories.ObservedBehavior

/-! Parent-relation transfers and separation boundaries for channel endpoint,
caller specification, cookie security, and untrusted input weaknesses
(CWE-291, 296, 297, 302, 304, 350, 614, 784, 1275, 1470). -/
namespace CWE.SoftwareChannelParents

open CWE

abbrev unitUnrestrictedEndpoint : EndpointRestriction Unit Unit Bool where
  established _ _ := True
  protectedOperation _ _ := True
  admits _ _ _ := True
  intended _ _ p := p = true

private theorem unitUnrestrictedEndpoint_holds :
    ImproperRestrictionOfChannelToIntendedEndpoints unitUnrestrictedEndpoint () :=
  ⟨(), trivial, trivial, false, trivial, by decide⟩

abbrev unitCallerSpec : CallerSpecification.Model Unit Unit Unit Unit Unit where
  behavior _ := SpecifiedBehavior.observed () () () (fun _ => False)
  required _ _ _ _ _ := True

private theorem unitCallerSpec_holds :
    ImproperFollowingOfSpecificationByCaller unitCallerSpec () :=
  ⟨.protocol, (), trivial, (), (), (), ⟨⟨rfl, rfl⟩, trivial⟩, ⟨rfl, rfl, rfl⟩, fun h => h⟩

abbrev unitUntrustedInput : UntrustedSecurityInput Unit Unit Bool Unit where
  input := {
    inScope _ := True
    reached _ := True
    actual _ _ := true
    feasible _ _ := True
    check _ f := some (f ())
    canSupply _ _ := True
  }
  required _ := True
  actor _ := ()
  untrusted _ _ := True
  canModify _ _ _ _ := True
  modified _ _ _ _ := True
  permitted _ f := f () = false
  effect _ _ := True

private theorem unitUntrustedInput_holds :
    RelianceOnUntrustedInputs unitUntrustedInput () := by
  refine ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, (), (fun _ => false), ?_⟩
  refine ⟨⟨fun _ => false, trivial, fun other h => False.elim (h rfl), by decide⟩,
    ⟨trivial, trivial, fun other h => False.elim (h rfl), by decide, trivial, trivial, trivial⟩,
    Or.inl rfl, ⟨rfl, by decide, trivial⟩⟩

/-! ### CWE-291 -> CWE-923 -/

theorem ipAuthentication_implies_endpointRestriction
    {Site Field Value Occurrence Channel Peer : Type}
    {m : IPAuthentication Site Field Value}
    {e : EndpointRestriction Occurrence Channel Peer}
    {site : Site} {occurrence : Occurrence}
    (child : IPAddressAuthentication m site)
    (bridge : m.input.Applies site → m.authenticates site →
      ∀ field, m.isIPAddress field → m.input.Depends site field →
      ImproperRestrictionOfChannelToIntendedEndpoints e occurrence) :
    ImproperRestrictionOfChannelToIntendedEndpoints e occurrence := by
  rcases child with ⟨hApp, hAuth, field, hIP, hDep⟩
  exact bridge hApp hAuth field hIP hDep

abbrev noIPAuth : IPAuthentication Unit Unit Unit where
  input := {
    inScope _ := True
    reached _ := True
    actual _ _ := ()
    feasible _ _ := True
    check _ _ := some true
    canSupply _ _ := True
  }
  authenticates _ := False
  isIPAddress _ := False

theorem endpointRestriction_without_ipAuth_boundary :
    ImproperRestrictionOfChannelToIntendedEndpoints unitUnrestrictedEndpoint () ∧
      ¬ IPAddressAuthentication noIPAuth () := by
  refine ⟨unitUnrestrictedEndpoint_holds, ?_⟩
  rintro ⟨_, hAuth, _⟩
  exact hAuth

/-! ### CWE-296 -> CWE-573 -/

theorem certChain_implies_callerSpecification
    {Occurrence Certificate Context Subject Scenario Outcome Specification : Type}
    {m : CertificateChainValidation Occurrence Certificate}
    {c : CallerSpecification.Model Context Subject Scenario Outcome Specification}
    {occurrence : Occurrence} {context : Context}
    (child : ImproperCertificateTrustChain m occurrence)
    (origin : CallerSpecification.Origin) (specification : Specification)
    (violates : ¬ m.validation.validation.Correct occurrence →
      SpecifiedBehavior.Violation (c.forRequirement origin specification) context) :
    ImproperFollowingOfSpecificationByCaller c context :=
  ⟨origin, specification, violates child.2⟩

abbrev goodCertChain : CertificateChainValidation Unit Unit where
  site := {
    inScope _ := True
    received _ := True
    mustValidate _ := True
    check _ := some true
  }
  leaf _ := ()
  issuers _ := []
  trust := {
    signedBy _ _ _ := True
    selfSigned _ _ := False
    issuerEligible _ _ := True
    rootTrusted _ _ := True
  }

theorem callerSpecification_without_certChain_boundary :
    ImproperFollowingOfSpecificationByCaller unitCallerSpec () ∧
      ¬ ImproperCertificateTrustChain goodCertChain () := by
  refine ⟨unitCallerSpec_holds, ?_⟩
  rintro ⟨_, hNotCorr⟩
  exact hNotCorr ⟨true, rfl, fun _ => trivial, fun _ => rfl⟩

/-! ### CWE-297 -> CWE-923 -/

theorem certHost_implies_endpointRestriction
    {Occurrence Certificate Host Channel Peer : Type}
    {m : CertificateHostValidation Occurrence Certificate Host}
    {e : EndpointRestriction Occurrence Channel Peer}
    {occurrence : Occurrence}
    (child : ImproperCertificateHostValidation m occurrence)
    (channel : Channel)
    (established : e.established occurrence channel)
    (protectedOp : e.protectedOperation occurrence channel)
    (admitsUnintended : m.communicating occurrence → ¬ m.validation.validation.Correct occurrence →
      ∃ peer, e.admits occurrence channel peer ∧ ¬ e.intended occurrence channel peer) :
    ImproperRestrictionOfChannelToIntendedEndpoints e occurrence :=
  ⟨channel, established, protectedOp, admitsUnintended child.1 child.2.2⟩

abbrev goodCertHost : CertificateHostValidation Unit Unit Unit where
  site := goodCertChain.site
  certificate _ := ()
  host _ := ()
  communicating _ := False
  associated _ _ _ := True

theorem endpointRestriction_without_certHost_boundary :
    ImproperRestrictionOfChannelToIntendedEndpoints unitUnrestrictedEndpoint () ∧
      ¬ ImproperCertificateHostValidation goodCertHost () := by
  refine ⟨unitUnrestrictedEndpoint_holds, ?_⟩
  rintro ⟨hComm, _⟩
  exact hComm

/-! ### CWE-302 -> CWE-807 -/

theorem assumedImmutable_implies_untrustedInputs
    {Site Field Value Actor : Type}
    {m : AssumedImmutableAuthentication Site Field Value}
    {u : UntrustedSecurityInput Site Field Value Actor}
    {site : Site}
    (sameInput : u.input = m.input)
    (child : AssumedImmutableAuthenticationData m site)
    (required : u.required site)
    (bridge : ∀ field,
      m.assumedImmutable site field → m.input.Depends site field → m.input.AttackerControls site field →
      ∃ original, u.CausedBypass site field original) :
    RelianceOnUntrustedInputs u site := by
  rcases child with ⟨hApp, _, field, hImm, hDep, hCtrl⟩
  rcases bridge field hImm hDep hCtrl with ⟨original, hBypass⟩
  refine ⟨⟨?_, required⟩, field, original, hBypass⟩
  rw [sameInput]
  exact hApp

abbrev noImmutableAuth : AssumedImmutableAuthentication Unit Unit Bool where
  input := unitUntrustedInput.input
  authenticates _ := False
  assumedImmutable _ _ := False

theorem untrustedInputs_without_assumedImmutable_boundary :
    RelianceOnUntrustedInputs unitUntrustedInput () ∧
      ¬ AssumedImmutableAuthenticationData noImmutableAuth () := by
  refine ⟨unitUntrustedInput_holds, ?_⟩
  rintro ⟨_, hAuth, _⟩
  exact hAuth

/-! ### CWE-304 -> CWE-573 -/

theorem missingAuthStep_implies_callerSpecification
    {Context Input Output Step Assurance Subject Scenario Outcome Specification : Type}
    {m : AuthenticationSteps Context Input Output Step Assurance}
    {c : CallerSpecification.Model Context Subject Scenario Outcome Specification}
    {context : Context}
    (child : MissingCriticalAuthenticationStep m context)
    (bridge : m.algorithm.inScope context → m.techniqueUsed context →
      ∀ input step, m.algorithm.inputAllowed context input → m.requiredStep context step →
        ¬ m.performed context input step → m.Weakened context input step →
      ImproperFollowingOfSpecificationByCaller c context) :
    ImproperFollowingOfSpecificationByCaller c context := by
  rcases child with ⟨hScope, hTech, input, step, hAllow, hReq, hNotPerf, hWeak⟩
  exact bridge hScope hTech input step hAllow hReq hNotPerf hWeak

abbrev noSkippedAuthStep : AuthenticationSteps Unit Unit Unit Unit Unit where
  algorithm := {
    inScope _ := True
    required _ := True
    inputAllowed _ _ := True
    reference _ _ := ()
    implementation _ _ := ()
  }
  techniqueUsed _ := False
  requiredStep _ _ := False
  performed _ _ _ := True
  restored _ _ _ := ()
  establishes _ _ _ _ := True

theorem callerSpecification_without_missingAuthStep_boundary :
    ImproperFollowingOfSpecificationByCaller unitCallerSpec () ∧
      ¬ MissingCriticalAuthenticationStep noSkippedAuthStep () := by
  refine ⟨unitCallerSpec_holds, ?_⟩
  rintro ⟨_, hTech, _⟩
  exact hTech

/-! ### CWE-350 -> CWE-807 -/

theorem reverseDNS_implies_untrustedInputs
    {Site Address Hostname Field Value Actor : Type}
    {m : ReverseDNSValidation Site Address Hostname}
    {u : UntrustedSecurityInput Site Field Value Actor}
    {site : Site}
    (child : ImproperReverseDNSAssociation m site)
    (applies : u.Applies site)
    (bypass : ¬ m.Ensured site → ∃ field original, u.CausedBypass site field original) :
    RelianceOnUntrustedInputs u site :=
  ⟨applies, bypass child.2⟩

abbrev noReverseDNS : ReverseDNSValidation Unit Unit Unit where
  site := {
    inScope _ := False
    received _ := False
    mustValidate _ := False
    check _ := some true
  }
  address _ := ()
  hostname _ := none
  reverseObserved _ _ _ := False
  forwardObserved _ _ _ := False
  trustedResolution _ _ := False
  usedForSecurity _ _ := False
  admitted _ := False

theorem untrustedInputs_without_reverseDNS_boundary :
    RelianceOnUntrustedInputs unitUntrustedInput () ∧
      ¬ ImproperReverseDNSAssociation noReverseDNS () := by
  refine ⟨unitUntrustedInput_holds, ?_⟩
  rintro ⟨hApp, _⟩
  exact hApp.1.1

/-! ### CWE-614 -> CWE-319 -/

theorem cookieWithoutSecure_implies_cleartextTransmission
    {Occurrence Request Cookie CookieContext Information SameSite Carrier Resource Channel Actor : Type}
    {m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite}
    {d : DataDisclosure Occurrence Information Carrier Resource Channel Actor}
    {occurrence : Occurrence}
    (child : SensitiveHttpsCookieWithoutSecure m occurrence)
    (bridge : ∀ event,
      m.SensitiveUse occurrence event → m.httpsSession event.request event.context →
      event.attributes.secure = false →
      CleartextTransmissionOfSensitiveData d occurrence) :
    CleartextTransmissionOfSensitiveData d occurrence := by
  rcases child with ⟨event, hSens, hHttps, hNotSec⟩
  exact bridge event hSens hHttps hNotSec

abbrev unitCleartextDisclosure : DataDisclosure Unit Unit Unit Unit Unit Unit where
  handling := {
    inScope _ := True
    reached _ := True
    information _ := ()
    artifact _ := some ((), .transmitted ())
    carries _ _ := True
    sensitive _ := True
    critical _ := False
    encryptedBefore _ _ _ _ := False
    cleartext _ _ := True
    cleartext_not_encrypted _ _ _ _ _ h := h
  }
  canObserve _ _ _ := True
  canRecover _ _ _ := True
  authorized _ _ := False

abbrev noCookieEvent : CookieSecurity Unit Unit Unit Unit Unit Unit where
  inScope _ := True
  reached _ := True
  event _ := none
  uses _ _ _ _ _ := False
  sensitive _ := True
  httpsSession _ _ := True
  insecureSameSite _ _ := False

theorem cleartextTransmission_without_cookieSecure_boundary :
    CleartextTransmissionOfSensitiveData unitCleartextDisclosure () ∧
      ¬ SensitiveHttpsCookieWithoutSecure noCookieEvent () := by
  refine ⟨⟨(), (), (), ⟨trivial, trivial, rfl, trivial⟩, Or.inl trivial, trivial, trivial, fun h => h⟩, ?_⟩
  rintro ⟨_, hSens, _⟩
  cases hSens.1.2.2.1

/-! ### CWE-784 -> CWE-565 -/

theorem cookieSecurityDecision_implies_cookieOperation
    {Site Field Value Actor Cookie User Target Setting Input Result : Type}
    {m : CookieSecurityDecision Site Field Value Actor Cookie User Target}
    {op : CookieOperation User Setting Input Result}
    {site : Site} {actual : Input}
    (child : RelianceOnCookiesWithoutValidation m site)
    (bridge : m.security.Applies site →
      ∀ field original, m.cookieField site field → m.security.CausedBypass site field original →
        ¬ m.Valid site →
      RelianceOnCookieWithoutUserValidation op actual) :
    RelianceOnCookieWithoutUserValidation op actual := by
  rcases child with ⟨hApp, field, original, hCookie, hBypass, hInv⟩
  exact bridge hApp field original hCookie hBypass hInv

abbrev unitCookieOp2 : CookieOperation Unit Bool Bool Bool where
  user := ()
  cookie := True
  critical := True
  feasible _ := True
  setting b := some b
  performed _ := True
  effect b := some b
  validFor _ _ := some false

abbrev validCookieDecision : CookieSecurityDecision Unit Unit Bool Unit Unit Unit Unit where
  security := unitUntrustedInput
  cookieField _ _ := False
  user _ := ()
  target _ := ()
  cookie _ _ := some ()
  validFor _ _ _ _ := True
  validation _ _ := some true

theorem cookieOperation_without_784_boundary :
    RelianceOnCookieWithoutUserValidation unitCookieOp2 true ∧
      ¬ RelianceOnCookiesWithoutValidation validCookieDecision () := by
  refine ⟨⟨trivial, trivial, trivial, rfl, false, by decide,
      ⟨trivial, trivial, by decide⟩⟩, ?_⟩
  rintro ⟨_, _, _, hField, _⟩
  exact hField

/-! ### CWE-1275 -> CWE-923 -/

theorem cookieSameSite_implies_endpointRestriction
    {Occurrence Request Cookie CookieContext Information SameSite Channel Peer : Type}
    {m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite}
    {e : EndpointRestriction Occurrence Channel Peer}
    {occurrence : Occurrence}
    (child : SensitiveCookieWithImproperSameSite m occurrence)
    (bridge : ∀ event,
      m.SensitiveUse occurrence event →
      (event.attributes.sameSite = none ∨
        ∃ value, event.attributes.sameSite = some value ∧ m.insecureSameSite event.context value) →
      ImproperRestrictionOfChannelToIntendedEndpoints e occurrence) :
    ImproperRestrictionOfChannelToIntendedEndpoints e occurrence := by
  rcases child with ⟨event, hSens, hSameSite⟩
  exact bridge event hSens hSameSite

theorem endpointRestriction_without_cookieSameSite_boundary :
    ImproperRestrictionOfChannelToIntendedEndpoints unitUnrestrictedEndpoint () ∧
      ¬ SensitiveCookieWithImproperSameSite noCookieEvent () := by
  refine ⟨unitUnrestrictedEndpoint_holds, ?_⟩
  rintro ⟨_, hSens, _⟩
  cases hSens.1.2.2.1

/-! ### CWE-1470 -> CWE-923 -/

theorem externalIdentity_implies_endpointRestriction
    {Occurrence Account User Identifier Channel Peer : Type}
    {m : ExternalIdentityVerification Occurrence Account User Identifier}
    {e : EndpointRestriction Occurrence Channel Peer}
    {occurrence : Occurrence}
    (child : ImproperExternalIdentityVerification m occurrence)
    (bridge : m.inScope occurrence → ∀ account user identifier,
      m.supportsAccount occurrence account → m.associated occurrence account user identifier →
      ¬ m.properlyVerifiesControl occurrence account user identifier →
      ImproperRestrictionOfChannelToIntendedEndpoints e occurrence) :
    ImproperRestrictionOfChannelToIntendedEndpoints e occurrence := by
  rcases child with ⟨hScope, account, user, identifier, hSupp, hAssoc, hUnver⟩
  exact bridge hScope account user identifier hSupp hAssoc hUnver

abbrev verifiedExternalIdentity : ExternalIdentityVerification Unit Unit Unit Unit where
  inScope _ := True
  supportsAccount _ _ := True
  associated _ _ _ _ := True
  properlyVerifiesControl _ _ _ _ := True

theorem endpointRestriction_without_externalIdentity_boundary :
    ImproperRestrictionOfChannelToIntendedEndpoints unitUnrestrictedEndpoint () ∧
      ¬ ImproperExternalIdentityVerification verifiedExternalIdentity () :=
  ⟨unitUnrestrictedEndpoint_holds, verified_associations_exclude_1470 (fun _ _ _ _ => trivial)⟩

end CWE.SoftwareChannelParents
