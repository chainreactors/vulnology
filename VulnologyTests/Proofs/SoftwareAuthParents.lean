import Vulnology.CWE.SoftwareAuthParents

namespace VulnologyTests.Proofs.SoftwareAuthParents

theorem case_290_to_287_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Site Identity Evidence Actor : Type} {m : AuthenticationExecution Site Identity Evidence Actor} {site : Site} (child : AuthenticationSpoofing m site) (enforced : ∀ identity, m.establishes site identity → m.authentication.check site = some true) (legitimateSupport : ∀ identity, m.authentication.supports site (m.authentication.evidence site) identity → m.canPresent site (m.actor site) (m.authentication.evidence site) → m.legitimate site (m.actor site) identity), ImproperAuthentication m.authentication site
) :=
@CWE.SoftwareAuthParents.spoofing_implies_improperAuthentication

theorem case_290_to_287_boundary : (
open CWE CWE.SoftwareAuthParents in ImproperAuthentication nonSpoofingExec.authentication () ∧ ¬ AuthenticationSpoofing nonSpoofingExec ()
) :=
CWE.SoftwareAuthParents.improperAuth_without_spoofing_boundary

theorem case_291_to_290_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Site Field Value Identity Evidence Actor : Type} {m : IPAuthentication Site Field Value} {e : AuthenticationExecution Site Identity Evidence Actor} {site : Site} (child : IPAddressAuthentication m site) (bridge : m.input.Applies site → m.authenticates site → ∀ field, m.isIPAddress field → m.input.Depends site field → AuthenticationSpoofing e site), AuthenticationSpoofing e site
) :=
@CWE.SoftwareAuthParents.ipAuth_implies_spoofing

theorem case_291_to_290_boundary : (
open CWE CWE.SoftwareAuthParents in AuthenticationSpoofing unitSpoofingExec () ∧ ¬ IPAddressAuthentication noIPAuth ()
) :=
CWE.SoftwareAuthParents.spoofing_without_ipAuth_boundary

theorem case_293_to_290_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Site Field Value Identity Evidence Actor : Type} {m : RefererAuthentication Site Field Value} {e : AuthenticationExecution Site Identity Evidence Actor} {site : Site} (child : RefererFieldAuthentication m site) (bridge : m.input.Applies site → (m.authenticates site ∨ m.checksMessageIntegrity site) → ∀ field, m.isReferer field → m.input.Depends site field → m.input.AttackerControls site field → AuthenticationSpoofing e site), AuthenticationSpoofing e site
) :=
@CWE.SoftwareAuthParents.refererAuth_implies_spoofing

theorem case_293_to_290_boundary : (
open CWE CWE.SoftwareAuthParents in AuthenticationSpoofing unitSpoofingExec () ∧ ¬ RefererFieldAuthentication noRefererAuth ()
) :=
CWE.SoftwareAuthParents.spoofing_without_refererAuth_boundary

theorem case_294_to_287_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Site Identity Evidence Actor Message Target Moment : Type} {m : AuthenticationReplay Site Identity Evidence Actor Message Target Moment} {original replay : Site} (child : CaptureReplay m original replay) (enforced : ∀ identity, m.execution.establishes replay identity → m.execution.authentication.check replay = some true) (freshSupport : ∀ identity, m.execution.authentication.claimed replay = some identity → ¬ m.replayAuthorized original replay → ¬ m.execution.authentication.supports replay (m.execution.authentication.evidence replay) identity), ImproperAuthentication m.execution.authentication replay
) :=
@CWE.SoftwareAuthParents.captureReplay_implies_improperAuthentication

theorem case_294_to_287_boundary : (
open CWE CWE.SoftwareAuthParents in ImproperAuthentication noReplayModel.execution.authentication () ∧ ¬ CaptureReplay noReplayModel () ()
) :=
CWE.SoftwareAuthParents.improperAuth_without_captureReplay_boundary

theorem case_295_to_287_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Occurrence Certificate Site Identity Evidence : Type} {m : CertificateValidation Occurrence Certificate} {a : Authentication Site Identity Evidence} {occurrence : Occurrence} {site : Site} (child : ImproperCertificateValidation m occurrence) (applies : a.Applies site) (insufficientCheck : ¬ m.validation.Correct occurrence → ¬ a.CheckSufficient site), ImproperAuthentication a site
) :=
@CWE.SoftwareAuthParents.certValidation_implies_improperAuthentication

theorem case_295_to_287_boundary : (
open CWE CWE.SoftwareAuthParents in ImproperAuthentication unitBadAuth () ∧ ¬ ImproperCertificateValidation goodCertVal ()
) :=
CWE.SoftwareAuthParents.improperAuth_without_certValidation_boundary

theorem case_307_to_287_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Key Site Identity Evidence : Type} [DecidableEq Key] {m : AuthenticationAttemptRestriction Key} {window : AuthenticationAttemptWindow Key} {a : Authentication Site Identity Evidence} {site : Site} (child : ImproperAuthenticationAttemptRestriction m window) (bridge : m.inScope window → m.required window → m.feasible window → m.short window → 0 < window.width → window.budget < window.failedCount m.events → ImproperAuthentication a site), ImproperAuthentication a site
) :=
@CWE.SoftwareAuthParents.excessiveAuthAttempts_implies_improperAuthentication

theorem case_307_to_287_boundary : (
open CWE CWE.SoftwareAuthParents in ImproperAuthentication unitBadAuth () ∧ ¬ ImproperAuthenticationAttemptRestriction noAuthAttempts ⟨(), 0, 10, 3⟩
) :=
CWE.SoftwareAuthParents.improperAuth_without_excessiveAttempts_boundary

theorem case_350_to_290_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Site Address Hostname Identity Evidence Actor : Type} {m : ReverseDNSValidation Site Address Hostname} {e : AuthenticationExecution Site Identity Evidence Actor} {site : Site} (child : ImproperReverseDNSAssociation m site) (applies : e.authentication.SiteApplies site) (feasible : e.feasible site) (spoofed : ¬ m.Ensured site → ∃ identity, e.authentication.claimed site = some identity ∧ ¬ e.legitimate site (e.actor site) identity ∧ e.canPresent site (e.actor site) (e.authentication.evidence site) ∧ e.establishes site identity), AuthenticationSpoofing e site
) :=
@CWE.SoftwareAuthParents.reverseDNS_implies_spoofing

theorem case_350_to_290_boundary : (
open CWE CWE.SoftwareAuthParents in AuthenticationSpoofing unitSpoofingExec () ∧ ¬ ImproperReverseDNSAssociation noReverseDNS ()
) :=
CWE.SoftwareAuthParents.spoofing_without_reverseDNS_boundary

theorem case_521_to_1391_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Site Password Deployment Plan : Type} {m : PasswordRequirements Site Password} {c : CredentialAcquisition Site Deployment Password Plan} {site : Site} (child : WeakPasswordRequirements m site) (bridge : ∀ password, m.inScope site → m.reached site → m.required site → m.eligible site password → m.allows site password = true → ¬ m.strong site password → c.use.Used site password ∧ c.Obtainable site password), UseOfWeakCredentials c site
) :=
@CWE.SoftwareAuthParents.weakPasswordReq_implies_weakCredentials

theorem case_521_to_1391_boundary : (
open CWE CWE.SoftwareAuthParents in UseOfWeakCredentials unitWeakCred () ∧ ¬ WeakPasswordRequirements strongPasswordPolicy ()
) :=
CWE.SoftwareAuthParents.weakCredentials_without_weakPasswordReq_boundary

theorem case_521_to_287_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Site Password Identity Evidence : Type} {m : PasswordRequirements Site Password} {a : Authentication Site Identity Evidence} {site : Site} (child : WeakPasswordRequirements m site) (bridge : ∀ password, m.inScope site → m.reached site → m.required site → m.eligible site password → m.allows site password = true → ¬ m.strong site password → ImproperAuthentication a site), ImproperAuthentication a site
) :=
@CWE.SoftwareAuthParents.weakPasswordReq_implies_improperAuthentication

theorem case_521_to_287_boundary : (
open CWE CWE.SoftwareAuthParents in ImproperAuthentication unitBadAuth () ∧ ¬ WeakPasswordRequirements strongPasswordPolicy ()
) :=
CWE.SoftwareAuthParents.improperAuth_without_weakPasswordReq_boundary

theorem case_522_to_287_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Occurrence Information Carrier Resource Channel Actor Site Identity Evidence : Type} {m : CredentialProtection Occurrence Information Carrier Resource Channel Actor} {a : Authentication Site Identity Evidence} {occurrence : Occurrence} {site : Site} (child : InsufficientlyProtectedCredentials m occurrence) (bridge : m.authenticationCredential (m.disclosure.handling.information occurrence) → ∀ carrier location actor, m.disclosure.handling.Present occurrence carrier location → ¬ m.disclosure.authorized actor (m.disclosure.handling.information occurrence) → m.disclosure.canObserve actor location carrier → m.disclosure.canRecover actor carrier (m.disclosure.handling.information occurrence) → ImproperAuthentication a site), ImproperAuthentication a site
) :=
@CWE.SoftwareAuthParents.credentialProtection_implies_improperAuthentication

theorem case_522_to_287_boundary : (
open CWE CWE.SoftwareAuthParents in ImproperAuthentication unitBadAuth () ∧ ¬ InsufficientlyProtectedCredentials noCredProtFail ()
) :=
CWE.SoftwareAuthParents.improperAuth_without_credentialProtection_boundary

theorem case_640_to_287_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Site Identity Evidence Actor Address Credential Plan : Type} [DecidableEq Identity] [DecidableEq Actor] {m : PasswordRecovery Site Identity Evidence Actor Address Credential Plan} {site : Site} (child : WeakPasswordRecovery m site) (applies : m.setting.authentication.Applies site) (insufficientCheck : ((m.setting.changed site ∧ ¬ m.setting.Verified site) ∨ WeakRecoveryQuestion m site ∨ RecoveryMisdelivery m site ∨ RecoveryResetDenial m site ∨ RecoveryOriginalPasswordSent m site) → ¬ m.setting.authentication.CheckSufficient site), ImproperAuthentication m.setting.authentication site
) :=
@CWE.SoftwareAuthParents.weakRecovery_implies_improperAuthentication

theorem case_640_to_287_boundary : (
open CWE CWE.SoftwareAuthParents in ImproperAuthentication noRecoveryFlow.setting.authentication () ∧ ¬ WeakPasswordRecovery noRecoveryFlow ()
) :=
CWE.SoftwareAuthParents.improperAuth_without_weakRecovery_boundary

theorem case_645_to_287_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Request Payload Actor Site Identity Evidence : Type} {m : AccountLockout Request Payload Actor} {a : Authentication Site Identity Evidence} {site : Site} (child : OverlyRestrictiveAccountLockout m) (bridge : ∀ victim, m.inScope victim → m.required victim → m.authentic victim → ImproperAuthentication a site), ImproperAuthentication a site
) :=
@CWE.SoftwareAuthParents.lockout_implies_improperAuthentication

theorem case_645_to_287_boundary : (
open CWE CWE.SoftwareAuthParents in ImproperAuthentication unitBadAuth () ∧ ¬ OverlyRestrictiveAccountLockout noLockoutModel
) :=
CWE.SoftwareAuthParents.improperAuth_without_lockout_boundary

theorem case_798_to_287_transfer : (
open CWE CWE.SoftwareAuthParents in ∀ {Site Deployment Credential Identity Evidence : Type} {m : HardCodedCredential Site Deployment Credential} {a : Authentication Site Identity Evidence} {site : Site} (child : UseOfHardCodedCredentials m site) (bridge : ∀ credential, m.At site credential → ImproperAuthentication a site), ImproperAuthentication a site
) :=
@CWE.SoftwareAuthParents.hardCodedCred_implies_improperAuthentication

theorem case_798_to_287_boundary : (
open CWE CWE.SoftwareAuthParents in ImproperAuthentication unitBadAuth () ∧ ¬ UseOfHardCodedCredentials noHardCodedCred ()
) :=
CWE.SoftwareAuthParents.improperAuth_without_hardCodedCred_boundary

end VulnologyTests.Proofs.SoftwareAuthParents
