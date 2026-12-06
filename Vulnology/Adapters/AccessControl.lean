import Vulnology.Core.Verify
import Vulnology.CWE.AuthorizationRules

namespace Vulnology.Adapters.AccessControl

open CWE Vulnology.Core

/-- Typed evidence for an authorization check occurrence.
    Host boundary validates source hashes/spans once; Lean verifies the logic. -/
structure AuthzEvidence where
  inScope : Bool
  required : Bool
  intended : Bool
  specified : Bool
  effective : Bool
  check : Option Bool
  deriving DecidableEq, Repr

def AuthzEvidence.toAuthz (e : AuthzEvidence) : Authorization Unit where
  access := {
    inScope := fun _ => e.inScope = true
    intended := fun _ => e.intended = true
    specified := fun _ => e.specified = true
    effective := fun _ => e.effective = true
  }
  required := fun _ => e.required = true
  check := fun _ => e.check

/-- CWE-862: Missing Authorization. -/
def checkMissingAuthz (e : AuthzEvidence) : Bool :=
  e.inScope && e.required && e.check.isNone

theorem checkMissingAuthz_sound (e : AuthzEvidence) :
    checkMissingAuthz e = true ↔ MissingAuthorization e.toAuthz () := by
  cases e with
  | mk inScope req intd spec eff chk =>
    cases inScope <;> cases req <;> cases chk <;>
      simp [checkMissingAuthz, MissingAuthorization, Authorization.Applies, AuthzEvidence.toAuthz]

instance : DecidableWeakness AuthzEvidence (fun e => MissingAuthorization e.toAuthz ()) where
  check := checkMissingAuthz
  sound := checkMissingAuthz_sound

/-- CWE-863: Incorrect Authorization. -/
def checkIncorrectAuthz (e : AuthzEvidence) : Bool :=
  match e.check with
  | none => false
  | some decision => e.inScope && e.required && (decision != e.intended)

theorem checkIncorrectAuthz_sound (e : AuthzEvidence) :
    checkIncorrectAuthz e = true ↔ IncorrectAuthorization e.toAuthz () := by
  cases e with
  | mk inScope req intd spec eff chk =>
    cases inScope <;> cases req <;> cases intd <;> cases chk with
    | none =>
      simp [checkIncorrectAuthz, IncorrectAuthorization, Authorization.Applies, AuthzEvidence.toAuthz]
    | some d =>
      cases d <;>
        simp [checkIncorrectAuthz, IncorrectAuthorization, Authorization.Applies,
          Authorization.DecisionCorrect, Decision.Agrees, AuthzEvidence.toAuthz]

instance : DecidableWeakness AuthzEvidence (fun e => IncorrectAuthorization e.toAuthz ()) where
  check := checkIncorrectAuthz
  sound := checkIncorrectAuthz_sound

/-- CWE-285: Improper Authorization. -/
def checkImproperAuthz (e : AuthzEvidence) : Bool :=
  checkMissingAuthz e || checkIncorrectAuthz e

theorem checkImproperAuthz_sound (e : AuthzEvidence) :
    checkImproperAuthz e = true ↔ ImproperAuthorization e.toAuthz () := by
  rw [improperAuthorization_iff_missing_or_incorrect, checkImproperAuthz, Bool.or_eq_true,
    checkMissingAuthz_sound, checkIncorrectAuthz_sound]

instance : DecidableWeakness AuthzEvidence (fun e => ImproperAuthorization e.toAuthz ()) where
  check := checkImproperAuthz
  sound := checkImproperAuthz_sound

/-- CWE-284: Improper Access Control (specification failure or enforcement failure). -/
def checkImproperAccessControl (e : AuthzEvidence) : Bool :=
  e.inScope && !e.intended && (e.specified || e.effective)

theorem checkImproperAccessControl_sound (e : AuthzEvidence) :
    checkImproperAccessControl e = true ↔ ImproperAccessControl e.toAuthz.access () := by
  cases e with
  | mk inScope req intd spec eff chk =>
    cases inScope <;> cases intd <;> cases spec <;> cases eff <;>
      simp [checkImproperAccessControl, ImproperAccessControl, SpecificationFailure,
        EnforcementFailure, AuthzEvidence.toAuthz]

instance : DecidableWeakness AuthzEvidence (fun e => ImproperAccessControl e.toAuthz.access ()) where
  check := checkImproperAccessControl
  sound := checkImproperAccessControl_sound

/-- Explicit parent lift: CWE-862 -> CWE-285 (unconditional). -/
theorem lift_862_to_285 {e : AuthzEvidence} (h : MissingAuthorization e.toAuthz ()) :
    ImproperAuthorization e.toAuthz () :=
  missingAuthorization_implies_improperAuthorization h

/-- Explicit parent lift: CWE-862 -> CWE-284 (requires fail-open & unintended access). -/
theorem lift_862_to_284 {e : AuthzEvidence} (h : MissingAuthorization e.toAuthz ())
    (hUnintended : e.intended = false) (hFailOpen : e.effective = true) :
    ImproperAccessControl e.toAuthz.access () :=
  missingAuthorization_failOpen_implies_improperAccessControl h
    (by simp [AuthzEvidence.toAuthz, hUnintended])
    (fun _ => by simp [AuthzEvidence.toAuthz, hFailOpen])

/-- Explicit parent lift: CWE-863 -> CWE-285 (unconditional). -/
theorem lift_863_to_285 {e : AuthzEvidence} (h : IncorrectAuthorization e.toAuthz ()) :
    ImproperAuthorization e.toAuthz () :=
  incorrectAuthorization_implies_improperAuthorization h

/-- Explicit parent lift: CWE-863 -> CWE-284 (requires erroneous allow that is enforced). -/
theorem lift_863_to_284 {e : AuthzEvidence} (h : IncorrectAuthorization e.toAuthz ())
    (hAllows : e.check = some true) (hEffective : e.effective = true) :
    ImproperAccessControl e.toAuthz.access () :=
  incorrectAllowance_implies_improperAccessControl h
    (by simp [AuthzEvidence.toAuthz, hAllows])
    (fun _ => by simp [AuthzEvidence.toAuthz, hEffective])

end Vulnology.Adapters.AccessControl
