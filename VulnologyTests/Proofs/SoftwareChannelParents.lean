import Vulnology.CWE.SoftwareChannelParents

namespace VulnologyTests.Proofs.SoftwareChannelParents

theorem case_291_to_923_transfer : (
open CWE CWE.SoftwareChannelParents in ∀ {Site Field Value Occurrence Channel Peer : Type} {m : IPAuthentication Site Field Value} {e : EndpointRestriction Occurrence Channel Peer} {site : Site} {occurrence : Occurrence} (child : IPAddressAuthentication m site) (bridge : m.input.Applies site → m.authenticates site → ∀ field, m.isIPAddress field → m.input.Depends site field → ImproperRestrictionOfChannelToIntendedEndpoints e occurrence), ImproperRestrictionOfChannelToIntendedEndpoints e occurrence
) :=
@CWE.SoftwareChannelParents.ipAuthentication_implies_endpointRestriction

theorem case_291_to_923_boundary : (
open CWE CWE.SoftwareChannelParents in ImproperRestrictionOfChannelToIntendedEndpoints unitUnrestrictedEndpoint () ∧ ¬ IPAddressAuthentication noIPAuth ()
) :=
CWE.SoftwareChannelParents.endpointRestriction_without_ipAuth_boundary

theorem case_296_to_573_transfer : (
open CWE CWE.SoftwareChannelParents in ∀ {Occurrence Certificate Context Subject Scenario Outcome Specification : Type} {m : CertificateChainValidation Occurrence Certificate} {c : CallerSpecification.Model Context Subject Scenario Outcome Specification} {occurrence : Occurrence} {context : Context} (child : ImproperCertificateTrustChain m occurrence) (origin : CallerSpecification.Origin) (specification : Specification) (violates : ¬ m.validation.validation.Correct occurrence → SpecifiedBehavior.Violation (c.forRequirement origin specification) context), ImproperFollowingOfSpecificationByCaller c context
) :=
@CWE.SoftwareChannelParents.certChain_implies_callerSpecification

theorem case_296_to_573_boundary : (
open CWE CWE.SoftwareChannelParents in ImproperFollowingOfSpecificationByCaller unitCallerSpec () ∧ ¬ ImproperCertificateTrustChain goodCertChain ()
) :=
CWE.SoftwareChannelParents.callerSpecification_without_certChain_boundary

theorem case_297_to_923_transfer : (
open CWE CWE.SoftwareChannelParents in ∀ {Occurrence Certificate Host Channel Peer : Type} {m : CertificateHostValidation Occurrence Certificate Host} {e : EndpointRestriction Occurrence Channel Peer} {occurrence : Occurrence} (child : ImproperCertificateHostValidation m occurrence) (channel : Channel) (established : e.established occurrence channel) (protectedOp : e.protectedOperation occurrence channel) (admitsUnintended : m.communicating occurrence → ¬ m.validation.validation.Correct occurrence → ∃ peer, e.admits occurrence channel peer ∧ ¬ e.intended occurrence channel peer), ImproperRestrictionOfChannelToIntendedEndpoints e occurrence
) :=
@CWE.SoftwareChannelParents.certHost_implies_endpointRestriction

theorem case_297_to_923_boundary : (
open CWE CWE.SoftwareChannelParents in ImproperRestrictionOfChannelToIntendedEndpoints unitUnrestrictedEndpoint () ∧ ¬ ImproperCertificateHostValidation goodCertHost ()
) :=
CWE.SoftwareChannelParents.endpointRestriction_without_certHost_boundary

theorem case_302_to_807_transfer : (
open CWE CWE.SoftwareChannelParents in ∀ {Site Field Value Actor : Type} {m : AssumedImmutableAuthentication Site Field Value} {u : UntrustedSecurityInput Site Field Value Actor} {site : Site} (sameInput : u.input = m.input) (child : AssumedImmutableAuthenticationData m site) (required : u.required site) (bridge : ∀ field, m.assumedImmutable site field → m.input.Depends site field → m.input.AttackerControls site field → ∃ original, u.CausedBypass site field original), RelianceOnUntrustedInputs u site
) :=
@CWE.SoftwareChannelParents.assumedImmutable_implies_untrustedInputs

theorem case_302_to_807_boundary : (
open CWE CWE.SoftwareChannelParents in RelianceOnUntrustedInputs unitUntrustedInput () ∧ ¬ AssumedImmutableAuthenticationData noImmutableAuth ()
) :=
CWE.SoftwareChannelParents.untrustedInputs_without_assumedImmutable_boundary

theorem case_304_to_573_transfer : (
open CWE CWE.SoftwareChannelParents in ∀ {Context Input Output Step Assurance Subject Scenario Outcome Specification : Type} {m : AuthenticationSteps Context Input Output Step Assurance} {c : CallerSpecification.Model Context Subject Scenario Outcome Specification} {context : Context} (child : MissingCriticalAuthenticationStep m context) (bridge : m.algorithm.inScope context → m.techniqueUsed context → ∀ input step, m.algorithm.inputAllowed context input → m.requiredStep context step → ¬ m.performed context input step → m.Weakened context input step → ImproperFollowingOfSpecificationByCaller c context), ImproperFollowingOfSpecificationByCaller c context
) :=
@CWE.SoftwareChannelParents.missingAuthStep_implies_callerSpecification

theorem case_304_to_573_boundary : (
open CWE CWE.SoftwareChannelParents in ImproperFollowingOfSpecificationByCaller unitCallerSpec () ∧ ¬ MissingCriticalAuthenticationStep noSkippedAuthStep ()
) :=
CWE.SoftwareChannelParents.callerSpecification_without_missingAuthStep_boundary

theorem case_350_to_807_transfer : (
open CWE CWE.SoftwareChannelParents in ∀ {Site Address Hostname Field Value Actor : Type} {m : ReverseDNSValidation Site Address Hostname} {u : UntrustedSecurityInput Site Field Value Actor} {site : Site} (child : ImproperReverseDNSAssociation m site) (applies : u.Applies site) (bypass : ¬ m.Ensured site → ∃ field original, u.CausedBypass site field original), RelianceOnUntrustedInputs u site
) :=
@CWE.SoftwareChannelParents.reverseDNS_implies_untrustedInputs

theorem case_350_to_807_boundary : (
open CWE CWE.SoftwareChannelParents in RelianceOnUntrustedInputs unitUntrustedInput () ∧ ¬ ImproperReverseDNSAssociation noReverseDNS ()
) :=
CWE.SoftwareChannelParents.untrustedInputs_without_reverseDNS_boundary

theorem case_614_to_319_transfer : (
open CWE CWE.SoftwareChannelParents in ∀ {Occurrence Request Cookie CookieContext Information SameSite Carrier Resource Channel Actor : Type} {m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite} {d : DataDisclosure Occurrence Information Carrier Resource Channel Actor} {occurrence : Occurrence} (child : SensitiveHttpsCookieWithoutSecure m occurrence) (bridge : ∀ event, m.SensitiveUse occurrence event → m.httpsSession event.request event.context → event.attributes.secure = false → CleartextTransmissionOfSensitiveData d occurrence), CleartextTransmissionOfSensitiveData d occurrence
) :=
@CWE.SoftwareChannelParents.cookieWithoutSecure_implies_cleartextTransmission

theorem case_614_to_319_boundary : (
open CWE CWE.SoftwareChannelParents in CleartextTransmissionOfSensitiveData unitCleartextDisclosure () ∧ ¬ SensitiveHttpsCookieWithoutSecure noCookieEvent ()
) :=
CWE.SoftwareChannelParents.cleartextTransmission_without_cookieSecure_boundary

theorem case_784_to_565_transfer : (
open CWE CWE.SoftwareChannelParents in ∀ {Site Field Value Actor Cookie User Target Setting Input Result : Type} {m : CookieSecurityDecision Site Field Value Actor Cookie User Target} {op : CookieOperation User Setting Input Result} {site : Site} {actual : Input} (child : RelianceOnCookiesWithoutValidation m site) (bridge : m.security.Applies site → ∀ field original, m.cookieField site field → m.security.CausedBypass site field original → ¬ m.Valid site → RelianceOnCookieWithoutUserValidation op actual), RelianceOnCookieWithoutUserValidation op actual
) :=
@CWE.SoftwareChannelParents.cookieSecurityDecision_implies_cookieOperation

theorem case_784_to_565_boundary : (
open CWE CWE.SoftwareChannelParents in RelianceOnCookieWithoutUserValidation unitCookieOp2 true ∧ ¬ RelianceOnCookiesWithoutValidation validCookieDecision ()
) :=
CWE.SoftwareChannelParents.cookieOperation_without_784_boundary

theorem case_1275_to_923_transfer : (
open CWE CWE.SoftwareChannelParents in ∀ {Occurrence Request Cookie CookieContext Information SameSite Channel Peer : Type} {m : CookieSecurity Occurrence Request Cookie CookieContext Information SameSite} {e : EndpointRestriction Occurrence Channel Peer} {occurrence : Occurrence} (child : SensitiveCookieWithImproperSameSite m occurrence) (bridge : ∀ event, m.SensitiveUse occurrence event → (event.attributes.sameSite = none ∨ ∃ value, event.attributes.sameSite = some value ∧ m.insecureSameSite event.context value) → ImproperRestrictionOfChannelToIntendedEndpoints e occurrence), ImproperRestrictionOfChannelToIntendedEndpoints e occurrence
) :=
@CWE.SoftwareChannelParents.cookieSameSite_implies_endpointRestriction

theorem case_1275_to_923_boundary : (
open CWE CWE.SoftwareChannelParents in ImproperRestrictionOfChannelToIntendedEndpoints unitUnrestrictedEndpoint () ∧ ¬ SensitiveCookieWithImproperSameSite noCookieEvent ()
) :=
CWE.SoftwareChannelParents.endpointRestriction_without_cookieSameSite_boundary

theorem case_1470_to_923_transfer : (
open CWE CWE.SoftwareChannelParents in ∀ {Occurrence Account User Identifier Channel Peer : Type} {m : ExternalIdentityVerification Occurrence Account User Identifier} {e : EndpointRestriction Occurrence Channel Peer} {occurrence : Occurrence} (child : ImproperExternalIdentityVerification m occurrence) (bridge : m.inScope occurrence → ∀ account user identifier, m.supportsAccount occurrence account → m.associated occurrence account user identifier → ¬ m.properlyVerifiesControl occurrence account user identifier → ImproperRestrictionOfChannelToIntendedEndpoints e occurrence), ImproperRestrictionOfChannelToIntendedEndpoints e occurrence
) :=
@CWE.SoftwareChannelParents.externalIdentity_implies_endpointRestriction

theorem case_1470_to_923_boundary : (
open CWE CWE.SoftwareChannelParents in ImproperRestrictionOfChannelToIntendedEndpoints unitUnrestrictedEndpoint () ∧ ¬ ImproperExternalIdentityVerification verifiedExternalIdentity ()
) :=
CWE.SoftwareChannelParents.endpointRestriction_without_externalIdentity_boundary

end VulnologyTests.Proofs.SoftwareChannelParents
