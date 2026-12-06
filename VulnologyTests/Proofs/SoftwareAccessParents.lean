import Vulnology.CWE.SoftwareAccessParents

namespace VulnologyTests.Proofs.SoftwareAccessParents

theorem case_639_to_284_boundary : (
open CWE CWE.SoftwareAccessParents in ImproperAccessControl unitAccessViolation () ∧ ¬ UserControlledKeyBypass unmodifiableKeyAccess ()
) :=
CWE.SoftwareAccessParents.accessControl_without_keyBypass_boundary

theorem case_273_to_271_transfer : (
open CWE CWE.SoftwareAccessParents in ∀ {Attempt Capability Event Actor Resource Privilege : Type} {m : PrivilegeDropCheck Attempt Capability} {h : PrivilegedResourceHandoff Event Actor Resource Privilege} {attempt : Attempt} {event : Event} (child : ImproperPrivilegeDropCheck m attempt) (inScope : h.boundary.inScope event) (reached : h.boundary.reached event) (transferred : h.transferred event) (unhandledResidual : ¬ Decision.Correct (m.Succeeded attempt) (m.check attempt) → ∃ privilege, h.boundary.Residual event privilege ∧ ¬ h.recipientAuthority event (h.recipient event) privilege ∧ h.carried event (h.target event) privilege), PrivilegeDropBeforeHandoffFailure h event
) :=
@CWE.SoftwareAccessParents.privilegeDropCheck_implies_handoffFailure

theorem case_273_to_271_boundary : (
open CWE CWE.SoftwareAccessParents in PrivilegeDropBeforeHandoffFailure unitHandoffFailure () ∧ ¬ ImproperPrivilegeDropCheck checkedDrop ()
) :=
CWE.SoftwareAccessParents.handoffFailure_without_dropCheck_boundary

theorem case_274_to_269_transfer : (
open CWE CWE.SoftwareAccessParents in ∀ {Site Privilege Response Actor Priv Cap : Type} {m : PrivilegeOperationHandling Site Privilege Response} {p : PrivilegeManagement Actor Priv Cap} {site : Site} {actor : Actor} (child : ImproperInsufficientPrivilegeHandling m site) (bridge : m.inScope site → m.reached site → m.attempted site → ¬ m.sufficient site (m.held site) → ∀ response, m.responded site response → ¬ m.intended site response → ImproperPrivilegeManagement p actor), ImproperPrivilegeManagement p actor
) :=
@CWE.SoftwareAccessParents.insufficientPrivilegeHandling_implies_privilegeManagement

theorem case_274_to_269_boundary : (
open CWE CWE.SoftwareAccessParents in ImproperPrivilegeManagement unitPrivMgmt () ∧ ¬ ImproperInsufficientPrivilegeHandling sufficientHandling ()
) :=
CWE.SoftwareAccessParents.privilegeManagement_without_insufficientHandling_boundary

theorem case_282_to_284_transfer : (
open CWE CWE.SoftwareAccessParents in ∀ {Event Entity Resource Request : Type} {m : OwnershipManagement Event Entity Resource} {c : AccessControl Request} {event : Event} {request : Request} (child : ImproperOwnershipManagement m event) (inScope : c.inScope request) (unintended : ¬ c.intended request) (grantsAccess : ((m.assigned event ∧ ¬ m.Proper event) ∨ (m.verificationRequired event ∧ ¬ Decision.Correct (m.Proper event) (m.check event))) → c.effective request), ImproperAccessControl c request
) :=
@CWE.SoftwareAccessParents.ownershipManagement_implies_accessControl

theorem case_282_to_284_boundary : (
open CWE CWE.SoftwareAccessParents in ImproperAccessControl unitAccessViolation () ∧ ¬ ImproperOwnershipManagement properOwnership ()
) :=
CWE.SoftwareAccessParents.accessControl_without_ownership_boundary

theorem case_286_to_284_transfer : (
open CWE CWE.SoftwareAccessParents in ∀ {Environment User Operation Scenario Outcome Request : Type} {m : SpecifiedBehavior.Model (Environment × User) Operation Scenario Outcome} {c : AccessControl Request} {environment : Environment} {user : User} {request : Request} (child : IncorrectUserManagement m environment user) (inScope : c.inScope request) (unintended : ¬ c.intended request) (grantsAccess : SpecifiedBehavior.Violation m (environment, user) → c.effective request), ImproperAccessControl c request
) :=
@CWE.SoftwareAccessParents.userManagement_implies_accessControl

theorem case_286_to_284_boundary : (
open CWE CWE.SoftwareAccessParents in ImproperAccessControl unitAccessViolation () ∧ ¬ IncorrectUserManagement conformingUserMgmt () ()
) :=
CWE.SoftwareAccessParents.accessControl_without_userManagement_boundary

theorem case_287_to_284_transfer : (
open CWE CWE.SoftwareAccessParents in ∀ {Site Identity Evidence Request : Type} {m : Authentication Site Identity Evidence} {c : AccessControl Request} {site : Site} {request : Request} (child : ImproperAuthentication m site) (inScope : c.inScope request) (unintended : ¬ c.intended request) (grantsAccess : ¬ m.CheckSufficient site → c.effective request), ImproperAccessControl c request
) :=
@CWE.SoftwareAccessParents.authentication_implies_accessControl

theorem case_287_to_284_boundary : (
open CWE CWE.SoftwareAccessParents in ImproperAccessControl unitAccessViolation () ∧ ¬ ImproperAuthentication soundAuth ()
) :=
CWE.SoftwareAccessParents.accessControl_without_authentication_boundary

theorem case_522_to_668_transfer : (
open CWE CWE.SoftwareAccessParents in ∀ {Occurrence Information Carrier Resource Channel Actor Sphere Behavior : Type} {m : CredentialProtection Occurrence Information Carrier Resource Channel Actor} {c : ControlSphereExposure Occurrence Sphere Actor Resource Behavior} {occurrence : Occurrence} (child : InsufficientlyProtectedCredentials m occurrence) (bridge : m.authenticationCredential (m.disclosure.handling.information occurrence) → ∀ carrier location actor, m.disclosure.handling.Present occurrence carrier location → ¬ m.disclosure.authorized actor (m.disclosure.handling.information occurrence) → m.disclosure.canObserve actor location carrier → m.disclosure.canRecover actor carrier (m.disclosure.handling.information occurrence) → ExposureOfResourceToWrongSphere c occurrence), ExposureOfResourceToWrongSphere c occurrence
) :=
@CWE.SoftwareAccessParents.credentialProtection_implies_wrongSphere

theorem case_522_to_668_boundary : (
open CWE CWE.SoftwareAccessParents in ExposureOfResourceToWrongSphere unitWrongSphere () ∧ ¬ InsufficientlyProtectedCredentials noCredentialProtectionFailure ()
) :=
CWE.SoftwareAccessParents.wrongSphere_without_credentialProtection_boundary

theorem case_1470_to_285_transfer : (
open CWE CWE.SoftwareAccessParents in ∀ {Occurrence Account User Identifier Request : Type} {m : ExternalIdentityVerification Occurrence Account User Identifier} {a : Authorization Request} {occurrence : Occurrence} {request : Request} (child : ImproperExternalIdentityVerification m occurrence) (bridge : m.inScope occurrence → ∀ account user identifier, m.supportsAccount occurrence account → m.associated occurrence account user identifier → ¬ m.properlyVerifiesControl occurrence account user identifier → ImproperAuthorization a request), ImproperAuthorization a request
) :=
@CWE.SoftwareAccessParents.externalIdentity_implies_authorization

theorem case_1470_to_285_boundary : (
open CWE CWE.SoftwareAccessParents in ImproperAuthorization unitBadAuthz () ∧ ¬ ImproperExternalIdentityVerification verifiedExtId ()
) :=
CWE.SoftwareAccessParents.authorization_without_externalIdentity_boundary

end VulnologyTests.Proofs.SoftwareAccessParents
