import Vulnology.Core.Verify
import Vulnology.CWE.CWE287ImproperAuthentication
import Vulnology.CWE.CWE306MissingCriticalAuthentication
import Vulnology.CWE.CWE798HardCodedCredentials
import Vulnology.CWE.CWE295ImproperCertificateValidation

namespace Vulnology.Adapters.Authentication

open CWE Vulnology.Core

/-! ### CWE-287 / CWE-306: Authentication & Missing Critical Authentication -/

structure AuthEvidence where
  inScope : Bool
  reached : Bool
  required : Bool
  hasClaimedIdentity : Bool
  evidenceSupportsClaim : Bool
  requiresProvableIdentity : Bool
  significantResources : Bool
  check : Option Bool
  deriving DecidableEq, Repr

def AuthEvidence.toAuth (e : AuthEvidence) : Authentication Unit Unit Unit where
  inScope := fun _ => e.inScope = true
  reached := fun _ => e.reached = true
  required := fun _ => e.required = true
  claimed := fun _ => if e.hasClaimedIdentity then some () else none
  evidence := fun _ => ()
  supports := fun _ _ _ => e.evidenceSupportsClaim = true
  check := fun _ => e.check

def AuthEvidence.toCriticalAuth (e : AuthEvidence) : CriticalAuthentication Unit Unit Unit Unit where
  authentication := e.toAuth
  functionality := fun _ => ()
  requiresProvableIdentity := fun _ => e.requiresProvableIdentity = true
  significantResources := fun _ => e.significantResources = true

/-- CWE-287: Improper Authentication. -/
def checkImproperAuth (e : AuthEvidence) : Bool :=
  e.inScope && e.reached && e.required && e.hasClaimedIdentity &&
    match e.check with
    | none => true
    | some true => !e.evidenceSupportsClaim
    | some false => false

theorem checkImproperAuth_sound (e : AuthEvidence) :
    checkImproperAuth e = true ↔ ImproperAuthentication e.toAuth () := by
  cases e with
  | mk inScope reach req claim supp prov sig chk =>
    cases inScope <;> cases reach <;> cases req <;> cases claim <;> cases supp <;> cases chk with
    | none =>
      simp [checkImproperAuth, ImproperAuthentication, Authentication.Applies,
        Authentication.SiteApplies, Authentication.CheckSufficient, Decision.Sound,
        AuthEvidence.toAuth]
    | some d =>
      cases d <;>
        simp [checkImproperAuth, ImproperAuthentication, Authentication.Applies,
          Authentication.SiteApplies, Authentication.CheckSufficient, Authentication.Proven,
          Decision.Sound, AuthEvidence.toAuth]

instance : DecidableWeakness AuthEvidence (fun e => ImproperAuthentication e.toAuth ()) where
  check := checkImproperAuth
  sound := checkImproperAuth_sound

/-- CWE-306: Missing Authentication for Critical Function. -/
def checkMissingCriticalAuth (e : AuthEvidence) : Bool :=
  e.inScope && e.reached && (e.requiresProvableIdentity || e.significantResources) && e.check.isNone

theorem checkMissingCriticalAuth_sound (e : AuthEvidence) :
    checkMissingCriticalAuth e = true ↔ MissingCriticalAuthentication e.toCriticalAuth () := by
  cases e with
  | mk inScope reach req claim supp prov sig chk =>
    cases inScope <;> cases reach <;> cases prov <;> cases sig <;> cases chk <;>
      simp [checkMissingCriticalAuth, MissingCriticalAuthentication,
        AuthEvidence.toCriticalAuth, AuthEvidence.toAuth]

instance : DecidableWeakness AuthEvidence (fun e => MissingCriticalAuthentication e.toCriticalAuth ()) where
  check := checkMissingCriticalAuth
  sound := checkMissingCriticalAuth_sound

/-- Explicit parent lift: CWE-306 -> CWE-287 (requires both required=true and an identity claim). -/
theorem lift_306_to_287 {e : AuthEvidence} (h : MissingCriticalAuthentication e.toCriticalAuth ())
    (hReq : e.required = true) (hClaim : e.hasClaimedIdentity = true) :
    ImproperAuthentication e.toCriticalAuth.authentication () :=
  missingCriticalAuthentication_with_claim_implies_improperAuthentication h
    (by simp [AuthEvidence.toCriticalAuth, AuthEvidence.toAuth, hReq])
    ⟨(), by simp [AuthEvidence.toCriticalAuth, AuthEvidence.toAuth, hClaim]⟩

/-! ### CWE-798: Use of Hard-coded Credentials -/

structure HardCodedCredEvidence where
  inScope : Bool
  reached : Bool
  hasCredential : Bool
  used : Bool
  embedded : Bool
  canReplace : Bool
  deriving DecidableEq, Repr

def HardCodedCredEvidence.toModel (e : HardCodedCredEvidence) : HardCodedCredential Unit Unit Unit where
  use := {
    inScope := fun _ => e.inScope = true
    reached := fun _ => e.reached = true
    deployment := fun _ => ()
    credential := fun _ => if e.hasCredential then some () else none
    kind := fun _ => .password
    purpose := fun _ => .inboundAuthentication
    uses := fun _ _ => e.used = true
    potentiallyCritical := fun _ => True
  }
  embedded := fun _ _ => e.embedded = true
  canReplace := fun _ _ => e.canReplace = true

def checkHardCodedCred (e : HardCodedCredEvidence) : Bool :=
  e.inScope && e.reached && e.hasCredential && e.used && e.embedded && !e.canReplace

theorem checkHardCodedCred_sound (e : HardCodedCredEvidence) :
    checkHardCodedCred e = true ↔ UseOfHardCodedCredentials e.toModel () := by
  cases e with
  | mk inScope reach hasC used emb rep =>
    cases inScope <;> cases reach <;> cases hasC <;> cases used <;> cases emb <;> cases rep <;>
      simp [checkHardCodedCred, UseOfHardCodedCredentials, HardCodedCredential.At,
        CredentialUse.Used, HardCodedCredEvidence.toModel]

instance : DecidableWeakness HardCodedCredEvidence (fun e => UseOfHardCodedCredentials e.toModel ()) where
  check := checkHardCodedCred
  sound := checkHardCodedCred_sound

/-! ### CWE-295: Improper Certificate Validation -/

structure CertValidationEvidence where
  inScope : Bool
  received : Bool
  mustValidate : Bool
  certificateValid : Bool
  check : Option Bool
  deriving DecidableEq, Repr

def CertValidationEvidence.toModel (e : CertValidationEvidence) : CertificateValidation Unit Unit where
  site := {
    inScope := fun _ => e.inScope = true
    received := fun _ => e.received = true
    mustValidate := fun _ => e.mustValidate = true
    check := fun _ => e.check
  }
  certificate := fun _ => ()
  valid := fun _ _ => e.certificateValid = true

def checkCertValidation (e : CertValidationEvidence) : Bool :=
  e.inScope && e.received && e.mustValidate &&
    match e.check with
    | none => true
    | some decision => decision != e.certificateValid

theorem checkCertValidation_sound (e : CertValidationEvidence) :
    checkCertValidation e = true ↔ ImproperCertificateValidation e.toModel () := by
  cases e with
  | mk inScope recv must valid chk =>
    cases inScope <;> cases recv <;> cases must <;> cases valid <;> cases chk with
    | none =>
      simp [checkCertValidation, ImproperCertificateValidation, CertificateValidation.validation,
        InputValidation.Applies, InputValidation.Correct, Decision.Correct,
        CertValidationEvidence.toModel]
    | some d =>
      cases d <;>
        simp [checkCertValidation, ImproperCertificateValidation, CertificateValidation.validation,
          InputValidation.Applies, InputValidation.Correct, Decision.Correct, Decision.Agrees,
          CertValidationEvidence.toModel]

instance : DecidableWeakness CertValidationEvidence (fun e => ImproperCertificateValidation e.toModel ()) where
  check := checkCertValidation
  sound := checkCertValidation_sound

end Vulnology.Adapters.Authentication
