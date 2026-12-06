import Vulnology.CWE.AuthenticationReplayModel
import Vulnology.CWE.CWE291IpAuthentication
import Vulnology.CWE.CWE293RefererAuthentication
import Vulnology.CWE.CertificateValidationModel
import Vulnology.CWE.AuthenticationAttemptModel
import Vulnology.CWE.AuthDnsModel
import Vulnology.CWE.PasswordRequirementModel
import Vulnology.CWE.CredentialAcquisitionModel
import Vulnology.CWE.DataProtectionModel
import Vulnology.CWE.PasswordRecoveryModel
import Vulnology.Mod.LockoutModel
import Vulnology.CWE.CredentialProvenanceModel

/-! Parent-relation transfers and separation boundaries for authentication,
spoofing, credential, and lockout weaknesses
(CWE-290, 291, 293, 294, 295, 307, 350, 521, 522, 640, 645, 798). -/
namespace CWE.SoftwareAuthParents

open CWE

abbrev unitBadAuth : Authentication Unit Unit Unit where
  inScope _ := True
  reached _ := True
  required _ := True
  claimed _ := some ()
  evidence _ := ()
  supports _ _ _ := False
  check _ := some true

private theorem unitBadAuth_holds : ImproperAuthentication unitBadAuth () :=
  ⟨⟨⟨trivial, trivial, trivial⟩, (), rfl⟩,
    fun h => by
      have hProv : unitBadAuth.Proven () := Decision.sound_accepted_implies_property h rfl
      rcases hProv with ⟨_, _, hSupp⟩
      exact hSupp⟩

abbrev unitSpoofingExec : AuthenticationExecution Unit Unit Unit Unit where
  authentication := unitBadAuth
  actor _ := ()
  legitimate _ _ _ := False
  feasible _ := True
  canPresent _ _ _ := True
  establishes _ _ := True

private theorem unitSpoofing_holds : AuthenticationSpoofing unitSpoofingExec () :=
  ⟨⟨trivial, trivial, trivial⟩, trivial, (), rfl, fun h => h, trivial, trivial⟩

/-! ### CWE-290 -> CWE-287 -/

theorem spoofing_implies_improperAuthentication
    {Site Identity Evidence Actor : Type}
    {m : AuthenticationExecution Site Identity Evidence Actor} {site : Site}
    (child : AuthenticationSpoofing m site)
    (enforced : ∀ identity, m.establishes site identity → m.authentication.check site = some true)
    (legitimateSupport : ∀ identity,
      m.authentication.supports site (m.authentication.evidence site) identity →
      m.canPresent site (m.actor site) (m.authentication.evidence site) →
      m.legitimate site (m.actor site) identity) :
    ImproperAuthentication m.authentication site := by
  rcases child with ⟨hApplies, _, identity, hClaimed, hIllegit, hCanPres, hEst⟩
  refine ⟨⟨hApplies, identity, hClaimed⟩, ?_⟩
  intro hSound
  have hProv : m.authentication.Proven site :=
    Decision.sound_accepted_implies_property hSound (enforced identity hEst)
  rcases hProv with ⟨id2, hClaim2, hSupp⟩
  rw [hClaimed] at hClaim2
  cases hClaim2
  exact hIllegit (legitimateSupport identity hSupp hCanPres)

abbrev nonSpoofingExec : AuthenticationExecution Unit Unit Unit Unit where
  authentication := unitBadAuth
  actor _ := ()
  legitimate _ _ _ := True
  feasible _ := False
  canPresent _ _ _ := False
  establishes _ _ := False

theorem improperAuth_without_spoofing_boundary :
    ImproperAuthentication nonSpoofingExec.authentication () ∧
      ¬ AuthenticationSpoofing nonSpoofingExec () := by
  refine ⟨unitBadAuth_holds, ?_⟩
  rintro ⟨_, hFeas, _⟩
  exact hFeas

/-! ### CWE-291 -> CWE-290 -/

theorem ipAuth_implies_spoofing
    {Site Field Value Identity Evidence Actor : Type}
    {m : IPAuthentication Site Field Value}
    {e : AuthenticationExecution Site Identity Evidence Actor} {site : Site}
    (child : IPAddressAuthentication m site)
    (bridge : m.input.Applies site → m.authenticates site →
      ∀ field, m.isIPAddress field → m.input.Depends site field →
      AuthenticationSpoofing e site) :
    AuthenticationSpoofing e site := by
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

theorem spoofing_without_ipAuth_boundary :
    AuthenticationSpoofing unitSpoofingExec () ∧ ¬ IPAddressAuthentication noIPAuth () := by
  refine ⟨unitSpoofing_holds, ?_⟩
  rintro ⟨_, hAuth, _⟩
  exact hAuth

/-! ### CWE-293 -> CWE-290 -/

theorem refererAuth_implies_spoofing
    {Site Field Value Identity Evidence Actor : Type}
    {m : RefererAuthentication Site Field Value}
    {e : AuthenticationExecution Site Identity Evidence Actor} {site : Site}
    (child : RefererFieldAuthentication m site)
    (bridge : m.input.Applies site → (m.authenticates site ∨ m.checksMessageIntegrity site) →
      ∀ field, m.isReferer field → m.input.Depends site field → m.input.AttackerControls site field →
      AuthenticationSpoofing e site) :
    AuthenticationSpoofing e site := by
  rcases child with ⟨hApp, hUse, field, hRef, hDep, hCtrl⟩
  exact bridge hApp hUse field hRef hDep hCtrl

abbrev noRefererAuth : RefererAuthentication Unit Unit Unit where
  input := noIPAuth.input
  authenticates _ := False
  checksMessageIntegrity _ := False
  isReferer _ := False

theorem spoofing_without_refererAuth_boundary :
    AuthenticationSpoofing unitSpoofingExec () ∧ ¬ RefererFieldAuthentication noRefererAuth () := by
  refine ⟨unitSpoofing_holds, ?_⟩
  rintro ⟨_, hA | hI, _⟩
  · exact hA
  · exact hI

/-! ### CWE-294 -> CWE-287 -/

theorem captureReplay_implies_improperAuthentication
    {Site Identity Evidence Actor Message Target Moment : Type}
    {m : AuthenticationReplay Site Identity Evidence Actor Message Target Moment}
    {original replay : Site}
    (child : CaptureReplay m original replay)
    (enforced : ∀ identity, m.execution.establishes replay identity →
      m.execution.authentication.check replay = some true)
    (freshSupport : ∀ identity,
      m.execution.authentication.claimed replay = some identity →
      ¬ m.replayAuthorized original replay →
      ¬ m.execution.authentication.supports replay (m.execution.authentication.evidence replay) identity) :
    ImproperAuthentication m.execution.authentication replay := by
  rcases child.establishment with ⟨hApplies, _, identity, hClaimed, _, hEst⟩
  refine ⟨⟨hApplies, identity, hClaimed⟩, ?_⟩
  intro hSound
  have hProv : m.execution.authentication.Proven replay :=
    Decision.sound_accepted_implies_property hSound (enforced identity hEst)
  rcases hProv with ⟨id2, hClaim2, hSupp⟩
  rw [hClaimed] at hClaim2
  cases hClaim2
  exact freshSupport identity hClaimed child.unauthorizedReuse hSupp

abbrev noReplayModel : AuthenticationReplay Unit Unit Unit Unit Unit Unit Unit where
  before _ _ := False
  irreflexive _ h := h
  transitive h _ := h
  execution := nonSpoofingExec
  message _ := ()
  material _ := ()
  target _ := ()
  moment _ := ()
  captured _ _ := False
  minorChange _ _ := False
  replayAuthorized _ _ := True

theorem improperAuth_without_captureReplay_boundary :
    ImproperAuthentication noReplayModel.execution.authentication () ∧
      ¬ CaptureReplay noReplayModel () () := by
  refine ⟨unitBadAuth_holds, ?_⟩
  intro h
  exact h.later

/-! ### CWE-295 -> CWE-287 -/

theorem certValidation_implies_improperAuthentication
    {Occurrence Certificate Site Identity Evidence : Type}
    {m : CertificateValidation Occurrence Certificate}
    {a : Authentication Site Identity Evidence}
    {occurrence : Occurrence} {site : Site}
    (child : ImproperCertificateValidation m occurrence)
    (applies : a.Applies site)
    (insufficientCheck : ¬ m.validation.Correct occurrence → ¬ a.CheckSufficient site) :
    ImproperAuthentication a site :=
  ⟨applies, insufficientCheck child.2⟩

abbrev goodCertVal : CertificateValidation Unit Unit where
  site := {
    inScope _ := True
    received _ := True
    mustValidate _ := True
    check _ := some true
  }
  certificate _ := ()
  valid _ _ := True

theorem improperAuth_without_certValidation_boundary :
    ImproperAuthentication unitBadAuth () ∧ ¬ ImproperCertificateValidation goodCertVal () := by
  refine ⟨unitBadAuth_holds, ?_⟩
  rintro ⟨_, hNotCorr⟩
  exact hNotCorr ⟨true, rfl, fun _ => trivial, fun _ => rfl⟩

/-! ### CWE-307 -> CWE-287 -/

theorem excessiveAuthAttempts_implies_improperAuthentication
    {Key Site Identity Evidence : Type} [DecidableEq Key]
    {m : AuthenticationAttemptRestriction Key} {window : AuthenticationAttemptWindow Key}
    {a : Authentication Site Identity Evidence} {site : Site}
    (child : ImproperAuthenticationAttemptRestriction m window)
    (bridge : m.inScope window → m.required window → m.feasible window → m.short window →
      0 < window.width → window.budget < window.failedCount m.events →
      ImproperAuthentication a site) :
    ImproperAuthentication a site := by
  rcases child with ⟨hScope, hReq, hFeas, hShort, hWidth, hOver⟩
  exact bridge hScope hReq hFeas hShort hWidth hOver

abbrev noAuthAttempts : AuthenticationAttemptRestriction Unit where
  events := []
  inScope _ := True
  required _ := True
  feasible _ := True
  short _ := True

theorem improperAuth_without_excessiveAttempts_boundary :
    ImproperAuthentication unitBadAuth () ∧
      ¬ ImproperAuthenticationAttemptRestriction noAuthAttempts ⟨(), 0, 10, 3⟩ := by
  refine ⟨unitBadAuth_holds, ?_⟩
  rintro ⟨_, _, _, _, _, hOver⟩
  exact Nat.not_lt_zero _ hOver

/-! ### CWE-350 -> CWE-290 -/

theorem reverseDNS_implies_spoofing
    {Site Address Hostname Identity Evidence Actor : Type}
    {m : ReverseDNSValidation Site Address Hostname}
    {e : AuthenticationExecution Site Identity Evidence Actor} {site : Site}
    (child : ImproperReverseDNSAssociation m site)
    (applies : e.authentication.SiteApplies site)
    (feasible : e.feasible site)
    (spoofed : ¬ m.Ensured site →
      ∃ identity, e.authentication.claimed site = some identity ∧
        ¬ e.legitimate site (e.actor site) identity ∧
        e.canPresent site (e.actor site) (e.authentication.evidence site) ∧
        e.establishes site identity) :
    AuthenticationSpoofing e site :=
  ⟨applies, feasible, spoofed child.2⟩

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

theorem spoofing_without_reverseDNS_boundary :
    AuthenticationSpoofing unitSpoofingExec () ∧ ¬ ImproperReverseDNSAssociation noReverseDNS () := by
  refine ⟨unitSpoofing_holds, ?_⟩
  rintro ⟨hApp, _⟩
  exact hApp.1.1

/-! ### CWE-521 -> CWE-1391 -/

theorem weakPasswordReq_implies_weakCredentials
    {Site Password Deployment Plan : Type}
    {m : PasswordRequirements Site Password}
    {c : CredentialAcquisition Site Deployment Password Plan} {site : Site}
    (child : WeakPasswordRequirements m site)
    (bridge : ∀ password,
      m.inScope site → m.reached site → m.required site →
      m.eligible site password → m.allows site password = true → ¬ m.strong site password →
      c.use.Used site password ∧ c.Obtainable site password) :
    UseOfWeakCredentials c site := by
  rcases child with ⟨hScope, hReach, hReq, password, hElig, hAllow, hWeak⟩
  exact ⟨password, bridge password hScope hReach hReq hElig hAllow hWeak⟩

abbrev unitWeakCred : CredentialAcquisition Unit Unit Unit Unit where
  use := {
    inScope _ := True
    reached _ := True
    deployment _ := ()
    credential _ := some ()
    kind _ := .password
    purpose _ := .inboundAuthentication
    uses _ _ := True
    potentiallyCritical _ := True
  }
  method _ := .guess
  feasible _ _ := True
  produces _ _ := some ()
  attackerAuthorized _ _ := False

abbrev strongPasswordPolicy : PasswordRequirements Unit Unit where
  inScope _ := True
  reached _ := True
  required _ := False
  eligible _ _ := True
  allows _ _ := false
  strong _ _ := True

theorem weakCredentials_without_weakPasswordReq_boundary :
    UseOfWeakCredentials unitWeakCred () ∧ ¬ WeakPasswordRequirements strongPasswordPolicy () := by
  refine ⟨⟨(), ⟨trivial, trivial, rfl, trivial⟩, ⟨fun h => h, (), trivial, rfl⟩⟩, ?_⟩
  rintro ⟨_, _, hReq, _⟩
  exact hReq

/-! ### CWE-521 -> CWE-287 -/

theorem weakPasswordReq_implies_improperAuthentication
    {Site Password Identity Evidence : Type}
    {m : PasswordRequirements Site Password}
    {a : Authentication Site Identity Evidence} {site : Site}
    (child : WeakPasswordRequirements m site)
    (bridge : ∀ password,
      m.inScope site → m.reached site → m.required site →
      m.eligible site password → m.allows site password = true → ¬ m.strong site password →
      ImproperAuthentication a site) :
    ImproperAuthentication a site := by
  rcases child with ⟨hScope, hReach, hReq, password, hElig, hAllow, hWeak⟩
  exact bridge password hScope hReach hReq hElig hAllow hWeak

theorem improperAuth_without_weakPasswordReq_boundary :
    ImproperAuthentication unitBadAuth () ∧ ¬ WeakPasswordRequirements strongPasswordPolicy () :=
  ⟨unitBadAuth_holds, weakCredentials_without_weakPasswordReq_boundary.2⟩

/-! ### CWE-522 -> CWE-287 -/

theorem credentialProtection_implies_improperAuthentication
    {Occurrence Information Carrier Resource Channel Actor Site Identity Evidence : Type}
    {m : CredentialProtection Occurrence Information Carrier Resource Channel Actor}
    {a : Authentication Site Identity Evidence} {occurrence : Occurrence} {site : Site}
    (child : InsufficientlyProtectedCredentials m occurrence)
    (bridge : m.authenticationCredential (m.disclosure.handling.information occurrence) →
      ∀ carrier location actor,
        m.disclosure.handling.Present occurrence carrier location →
        ¬ m.disclosure.authorized actor (m.disclosure.handling.information occurrence) →
        m.disclosure.canObserve actor location carrier →
        m.disclosure.canRecover actor carrier (m.disclosure.handling.information occurrence) →
      ImproperAuthentication a site) :
    ImproperAuthentication a site := by
  rcases child with ⟨hCred, carrier, location, actor, hPres, hUnauth, hObs, hRec⟩
  exact bridge hCred carrier location actor hPres hUnauth hObs hRec

abbrev noCredProtFail : CredentialProtection Unit Unit Unit Unit Unit Unit where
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

theorem improperAuth_without_credentialProtection_boundary :
    ImproperAuthentication unitBadAuth () ∧
      ¬ InsufficientlyProtectedCredentials noCredProtFail () := by
  refine ⟨unitBadAuth_holds, ?_⟩
  rintro ⟨hCred, _⟩
  exact hCred

/-! ### CWE-640 -> CWE-287 -/

theorem weakRecovery_implies_improperAuthentication
    {Site Identity Evidence Actor Address Credential Plan : Type}
    [DecidableEq Identity] [DecidableEq Actor]
    {m : PasswordRecovery Site Identity Evidence Actor Address Credential Plan} {site : Site}
    (child : WeakPasswordRecovery m site)
    (applies : m.setting.authentication.Applies site)
    (insufficientCheck :
      ((m.setting.changed site ∧ ¬ m.setting.Verified site) ∨ WeakRecoveryQuestion m site ∨
        RecoveryMisdelivery m site ∨ RecoveryResetDenial m site ∨ RecoveryOriginalPasswordSent m site) →
      ¬ m.setting.authentication.CheckSufficient site) :
    ImproperAuthentication m.setting.authentication site :=
  ⟨applies, insufficientCheck child.2⟩

abbrev noRecoveryFlow : PasswordRecovery Unit Unit Unit Unit Unit Unit Unit where
  setting := {
    authentication := unitBadAuth
    target _ := ()
    feasible _ := False
    changed _ := False
  }
  forgotten _ := False
  withoutOriginal _ := False
  answers := unitWeakCred
  questionAuthenticates _ _ := False
  questionFor _ := ()
  delivered _ _ _ := False
  recoveryMaterial _ _ _ := False
  approvedRecipient _ _ _ := True
  original _ := none
  actor _ := ()
  attacker _ := False
  canInitiate _ := False
  executedHistory _ := False
  events _ := []
  now _ := 0
  limit _ := none
  short _ := False
  causallyDenied _ := False

theorem improperAuth_without_weakRecovery_boundary :
    ImproperAuthentication noRecoveryFlow.setting.authentication () ∧
      ¬ WeakPasswordRecovery noRecoveryFlow () := by
  refine ⟨unitBadAuth_holds, ?_⟩
  rintro ⟨⟨_, hForg, _⟩, _⟩
  exact hForg

/-! ### CWE-645 -> CWE-287 -/

theorem lockout_implies_improperAuthentication
    {Request Payload Actor Site Identity Evidence : Type}
    {m : AccountLockout Request Payload Actor}
    {a : Authentication Site Identity Evidence} {site : Site}
    (child : OverlyRestrictiveAccountLockout m)
    (bridge : ∀ victim, m.inScope victim → m.required victim → m.authentic victim →
      ImproperAuthentication a site) :
    ImproperAuthentication a site := by
  rcases child with ⟨_, victim, _, _, _, hScope, hReq, _, _, hAuth, _⟩
  exact bridge victim hScope hReq hAuth

abbrev noLockoutModel : AccountLockout Unit Unit Unit where
  actual := ⟨10, 3⟩
  repair := ⟨10, 3⟩
  initial := ⟨0, []⟩
  run _ s _ := s
  attempt _ := ⟨0, 0, ()⟩
  actor _ := ()
  legitimate _ _ := True
  authentic _ := True
  canSubmit _ _ := True
  easy _ _ := False
  acceptable _ := True
  inScope _ := False
  required _ := False

theorem improperAuth_without_lockout_boundary :
    ImproperAuthentication unitBadAuth () ∧ ¬ OverlyRestrictiveAccountLockout noLockoutModel := by
  refine ⟨unitBadAuth_holds, ?_⟩
  rintro ⟨_, _, _, _, _, hScope, _⟩
  exact hScope

/-! ### CWE-798 -> CWE-287 -/

theorem hardCodedCred_implies_improperAuthentication
    {Site Deployment Credential Identity Evidence : Type}
    {m : HardCodedCredential Site Deployment Credential}
    {a : Authentication Site Identity Evidence} {site : Site}
    (child : UseOfHardCodedCredentials m site)
    (bridge : ∀ credential, m.At site credential → ImproperAuthentication a site) :
    ImproperAuthentication a site := by
  rcases child with ⟨credential, hAt⟩
  exact bridge credential hAt

abbrev noHardCodedCred : HardCodedCredential Unit Unit Unit where
  use := unitWeakCred.use
  embedded _ _ := False
  canReplace _ _ := True

theorem improperAuth_without_hardCodedCred_boundary :
    ImproperAuthentication unitBadAuth () ∧ ¬ UseOfHardCodedCredentials noHardCodedCred () := by
  refine ⟨unitBadAuth_holds, ?_⟩
  rintro ⟨_, _, hEmb, _⟩
  exact hEmb

end CWE.SoftwareAuthParents
