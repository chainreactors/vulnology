import Vulnology.CWE.AccessControl
import Vulnology.Mod.PrivilegeReductionBoundary
import Vulnology.Mod.PrivilegeDropCheck
import Vulnology.Mod.PrivilegeHandling
import Vulnology.CWE.OwnershipModel
import Vulnology.CWE.CWE286IncorrectUserManagement
import Vulnology.CWE.AuthenticationModel
import Vulnology.CWE.DataProtectionModel
import Vulnology.CWE.ControlSphereModel
import Vulnology.CWE.ExternalIdentityModel

/-! Parent-relation transfers and separation boundaries for access control,
privilege management, ownership, user management, and authorization weaknesses
(CWE-273, 274, 282, 286, 287, 522, 639, 1470). -/
namespace CWE.SoftwareAccessParents

open CWE

abbrev unitAccessViolation : AccessControl Unit where
  inScope _ := True
  intended _ := False
  specified _ := True
  effective _ := True

private theorem unitAccessViolation_holds : ImproperAccessControl unitAccessViolation () :=
  Or.inl ⟨trivial, fun h => h, trivial⟩

/-! ### CWE-639 -> CWE-284 boundary -/

abbrev unmodifiableKeyAccess : KeyAccess Unit Unit Unit where
  inScope := True
  actor := ()
  original := ()
  replacement := ()
  canModify _ _ := False
  selects _ _ := True
  belongsTo _ _ := False
  entitled _ := False
  accessible _ _ := True

theorem accessControl_without_keyBypass_boundary :
    ImproperAccessControl unitAccessViolation () ∧
      ¬ UserControlledKeyBypass unmodifiableKeyAccess () := by
  refine ⟨unitAccessViolation_holds, ?_⟩
  rintro ⟨_, hNeq, _⟩
  exact hNeq rfl

/-! ### CWE-273 -> CWE-271 -/

theorem privilegeDropCheck_implies_handoffFailure
    {Attempt Capability Event Actor Resource Privilege : Type}
    {m : PrivilegeDropCheck Attempt Capability}
    {h : PrivilegedResourceHandoff Event Actor Resource Privilege}
    {attempt : Attempt} {event : Event}
    (child : ImproperPrivilegeDropCheck m attempt)
    (inScope : h.boundary.inScope event)
    (reached : h.boundary.reached event)
    (transferred : h.transferred event)
    (unhandledResidual : ¬ Decision.Correct (m.Succeeded attempt) (m.check attempt) →
      ∃ privilege, h.boundary.Residual event privilege ∧
        ¬ h.recipientAuthority event (h.recipient event) privilege ∧
        h.carried event (h.target event) privilege) :
    PrivilegeDropBeforeHandoffFailure h event :=
  ⟨inScope, reached, transferred, unhandledResidual child.2.2⟩

abbrev unitHandoffFailure : PrivilegedResourceHandoff Unit Unit Unit Unit where
  boundary := {
    inScope _ := True
    reached _ := True
    heldBefore _ _ := True
    mustDrop _ _ := True
    retained _ _ := True
  }
  recipient _ := ()
  target _ := ()
  transferred _ := True
  recipientAuthority _ _ _ := False
  carried _ _ _ := True

abbrev checkedDrop : PrivilegeDropCheck Unit Unit where
  inScope _ := True
  attempted _ := False
  expected _ _ := True
  actual _ _ := True
  check _ := some true

theorem handoffFailure_without_dropCheck_boundary :
    PrivilegeDropBeforeHandoffFailure unitHandoffFailure () ∧
      ¬ ImproperPrivilegeDropCheck checkedDrop () := by
  refine ⟨⟨trivial, trivial, trivial, (), ⟨trivial, trivial, trivial⟩, fun h => h, trivial⟩, ?_⟩
  rintro ⟨_, hAtt, _⟩
  exact hAtt

/-! ### CWE-274 -> CWE-269 -/

theorem insufficientPrivilegeHandling_implies_privilegeManagement
    {Site Privilege Response Actor Priv Cap : Type}
    {m : PrivilegeOperationHandling Site Privilege Response}
    {p : PrivilegeManagement Actor Priv Cap}
    {site : Site} {actor : Actor}
    (child : ImproperInsufficientPrivilegeHandling m site)
    (bridge : m.inScope site → m.reached site → m.attempted site → ¬ m.sufficient site (m.held site) →
      ∀ response, m.responded site response → ¬ m.intended site response →
      ImproperPrivilegeManagement p actor) :
    ImproperPrivilegeManagement p actor := by
  rcases child with ⟨hScope, hReach, hAtt, hInsuff, response, hResp, hNotInt⟩
  exact bridge hScope hReach hAtt hInsuff response hResp hNotInt

abbrev unitPrivMgmt : PrivilegeManagement Unit Unit Unit where
  operation := .assign
  inScope _ := True
  expected _ _ := False
  actual _ _ := True
  sphere p actor _ := p actor ()

abbrev sufficientHandling : PrivilegeOperationHandling Unit Unit Unit where
  inScope _ := True
  reached _ := True
  attempted _ := True
  held _ _ := True
  sufficient _ _ := True
  responded _ _ := False
  intended _ _ := True

theorem privilegeManagement_without_insufficientHandling_boundary :
    ImproperPrivilegeManagement unitPrivMgmt () ∧
      ¬ ImproperInsufficientPrivilegeHandling sufficientHandling () := by
  refine ⟨⟨trivial, (), fun h => h.mp trivial⟩, ?_⟩
  rintro ⟨_, _, _, hNotSuff, _⟩
  exact hNotSuff trivial

/-! ### CWE-282 -> CWE-284 -/

theorem ownershipManagement_implies_accessControl
    {Event Entity Resource Request : Type}
    {m : OwnershipManagement Event Entity Resource}
    {c : AccessControl Request} {event : Event} {request : Request}
    (child : ImproperOwnershipManagement m event)
    (inScope : c.inScope request)
    (unintended : ¬ c.intended request)
    (grantsAccess : ((m.assigned event ∧ ¬ m.Proper event) ∨
        (m.verificationRequired event ∧ ¬ Decision.Correct (m.Proper event) (m.check event))) →
      c.effective request) :
    ImproperAccessControl c request :=
  unauthorizedAccess_implies_improperAccessControl
    ⟨inScope, unintended, grantsAccess child.2.2⟩

abbrev properOwnership : OwnershipManagement Unit Unit Unit where
  inScope _ := True
  reached _ := True
  target _ := ()
  assigned _ := False
  allowed _ _ _ := True
  required _ _ _ := False
  mustHaveOwner _ _ := False
  actual _ _ _ := False
  verificationRequired _ := False
  check _ := some true

theorem accessControl_without_ownership_boundary :
    ImproperAccessControl unitAccessViolation () ∧
      ¬ ImproperOwnershipManagement properOwnership () := by
  refine ⟨unitAccessViolation_holds, ?_⟩
  rintro ⟨_, _, ⟨hAss, _⟩ | ⟨hVer, _⟩⟩
  · exact hAss
  · exact hVer

/-! ### CWE-286 -> CWE-284 -/

theorem userManagement_implies_accessControl
    {Environment User Operation Scenario Outcome Request : Type}
    {m : SpecifiedBehavior.Model (Environment × User) Operation Scenario Outcome}
    {c : AccessControl Request}
    {environment : Environment} {user : User} {request : Request}
    (child : IncorrectUserManagement m environment user)
    (inScope : c.inScope request)
    (unintended : ¬ c.intended request)
    (grantsAccess : SpecifiedBehavior.Violation m (environment, user) →
      c.effective request) :
    ImproperAccessControl c request :=
  unauthorizedAccess_implies_improperAccessControl
    ⟨inScope, unintended, grantsAccess child⟩

abbrev conformingUserMgmt : SpecifiedBehavior.Model (Unit × Unit) Unit Unit Unit where
  inScope _ := True
  specified _ _ _ := True
  performs _ _ _ _ := False
  conforms _ _ _ _ := True

theorem accessControl_without_userManagement_boundary :
    ImproperAccessControl unitAccessViolation () ∧
      ¬ IncorrectUserManagement conformingUserMgmt () () := by
  refine ⟨unitAccessViolation_holds, ?_⟩
  rintro ⟨_, _, _, _, _, hPerf, _⟩
  exact hPerf

/-! ### CWE-287 -> CWE-284 -/

theorem authentication_implies_accessControl
    {Site Identity Evidence Request : Type}
    {m : Authentication Site Identity Evidence}
    {c : AccessControl Request} {site : Site} {request : Request}
    (child : ImproperAuthentication m site)
    (inScope : c.inScope request)
    (unintended : ¬ c.intended request)
    (grantsAccess : ¬ m.CheckSufficient site → c.effective request) :
    ImproperAccessControl c request :=
  unauthorizedAccess_implies_improperAccessControl
    ⟨inScope, unintended, grantsAccess child.2⟩

abbrev soundAuth : Authentication Unit Unit Unit where
  inScope _ := True
  reached _ := True
  required _ := False
  claimed _ := none
  evidence _ := ()
  supports _ _ _ := True
  check _ := some true

theorem accessControl_without_authentication_boundary :
    ImproperAccessControl unitAccessViolation () ∧
      ¬ ImproperAuthentication soundAuth () := by
  refine ⟨unitAccessViolation_holds, ?_⟩
  rintro ⟨⟨⟨_, _, hReq⟩, _⟩, _⟩
  exact hReq

/-! ### CWE-522 -> CWE-668 -/

theorem credentialProtection_implies_wrongSphere
    {Occurrence Information Carrier Resource Channel Actor Sphere Behavior : Type}
    {m : CredentialProtection Occurrence Information Carrier Resource Channel Actor}
    {c : ControlSphereExposure Occurrence Sphere Actor Resource Behavior}
    {occurrence : Occurrence}
    (child : InsufficientlyProtectedCredentials m occurrence)
    (bridge : m.authenticationCredential (m.disclosure.handling.information occurrence) →
      ∀ carrier location actor,
        m.disclosure.handling.Present occurrence carrier location →
        ¬ m.disclosure.authorized actor (m.disclosure.handling.information occurrence) →
        m.disclosure.canObserve actor location carrier →
        m.disclosure.canRecover actor carrier (m.disclosure.handling.information occurrence) →
      ExposureOfResourceToWrongSphere c occurrence) :
    ExposureOfResourceToWrongSphere c occurrence := by
  rcases child with ⟨hCred, carrier, location, actor, hPres, hUnauth, hObs, hRec⟩
  exact bridge hCred carrier location actor hPres hUnauth hObs hRec

abbrev unitWrongSphere : ControlSphereExposure Unit Unit Unit Unit Unit where
  provided _ _ _ _ _ := True
  intended _ _ _ _ _ := some false

abbrev noCredentialProtectionFailure : CredentialProtection Unit Unit Unit Unit Unit Unit where
  disclosure := {
    handling := {
      inScope _ := True
      reached _ := True
      information _ := ()
      artifact _ := none
      carries _ _ := False
      sensitive _ := True
      critical _ := True
      encryptedBefore _ _ _ _ := False
      cleartext _ _ := False
      cleartext_not_encrypted _ _ _ _ h _ := h
    }
    canObserve _ _ _ := False
    canRecover _ _ _ := False
    authorized _ _ := True
  }
  authenticationCredential _ := False

theorem wrongSphere_without_credentialProtection_boundary :
    ExposureOfResourceToWrongSphere unitWrongSphere () ∧
      ¬ InsufficientlyProtectedCredentials noCredentialProtectionFailure () := by
  refine ⟨⟨(), (), (), (), trivial, rfl⟩, ?_⟩
  rintro ⟨hCred, _⟩
  exact hCred

/-! ### CWE-1470 -> CWE-285 -/

theorem externalIdentity_implies_authorization
    {Occurrence Account User Identifier Request : Type}
    {m : ExternalIdentityVerification Occurrence Account User Identifier}
    {a : Authorization Request} {occurrence : Occurrence} {request : Request}
    (child : ImproperExternalIdentityVerification m occurrence)
    (bridge : m.inScope occurrence → ∀ account user identifier,
      m.supportsAccount occurrence account → m.associated occurrence account user identifier →
      ¬ m.properlyVerifiesControl occurrence account user identifier →
      ImproperAuthorization a request) :
    ImproperAuthorization a request := by
  rcases child with ⟨hScope, account, user, identifier, hSupp, hAssoc, hUnver⟩
  exact bridge hScope account user identifier hSupp hAssoc hUnver

abbrev unitBadAuthz : Authorization Unit where
  access := unitAccessViolation
  required _ := True
  check _ := none

abbrev verifiedExtId : ExternalIdentityVerification Unit Unit Unit Unit where
  inScope _ := True
  supportsAccount _ _ := True
  associated _ _ _ _ := True
  properlyVerifiesControl _ _ _ _ := True

theorem authorization_without_externalIdentity_boundary :
    ImproperAuthorization unitBadAuthz () ∧
      ¬ ImproperExternalIdentityVerification verifiedExtId () := by
  refine ⟨⟨⟨trivial, trivial⟩, by rintro ⟨_, h, _⟩; cases h⟩,
    verified_associations_exclude_1470 (fun _ _ _ _ => trivial)⟩

end CWE.SoftwareAccessParents
