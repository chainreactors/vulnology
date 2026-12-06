import Vulnology.CWE.AdministratorControl
import Vulnology.CWE.SecureDesignPrinciples
import Vulnology.CWE.UiInteraction
import Vulnology.CWE.CredentialProvenanceModel

namespace CWE.AdministratorControl

/-- The independently established and approved design rule must include this
particular failure in its successful inspection of the same artifact. -/
theorem to_657 {m : SecurityAdministration S A R V} {s a v}
    {assessment : Conventions.Assessment Artifact S Failure} {established rule}
    (finding : LackOfAdministratorControlOverSecurity m s a v)
    (approved : rule ∈ assessment.approved) (principle : established rule)
    (reported : LackOfAdministratorControlOverSecurity m s a v →
      ∃ sites, rule.check assessment.artifact = .ok sites ∧ s ∈ sites) :
    ViolationOfSecureDesignPrinciples assessment established := by
  obtain ⟨sites, checked, member⟩ := reported finding
  exact SecureDesign.violation_iff _ _ |>.mpr ⟨rule, approved, principle, sites, checked,
    fun empty => by simp [empty] at member⟩

/-- A missing UI implementation supports the parent only when any effective
administrative route for the required value would implement this feature. -/
theorem from_447 {m : SecurityAdministration S A R V} {s a v} {e : UI.Interaction C Action}
    (child : UnimplementedFeatureInUI e) (feature : e.security = true → m.usesSecurityFeature s)
    (admin : m.administrator s a) (needed : m.needed s v)
    (allRoutes : m.CanSet s a v → e.implemented = true) :
    LackOfAdministratorControlOverSecurity m s a v := by
  refine ⟨feature child.1, admin, needed, fun route => ?_⟩
  exact Bool.false_ne_true (child.2.2.2.symm.trans (allRoutes route))

/-- A supported replacement route must change the exact credential in use. -/
theorem from_798 {m : SecurityAdministration S A R V} {s a v}
    {credentials : HardCodedCredential S Deployment Credential}
    (child : UseOfHardCodedCredentials credentials s)
    (feature : m.usesSecurityFeature s) (admin : m.administrator s a) (needed : m.needed s v)
    (replacement : ∀ credential, credentials.At s credential → m.CanSet s a v → credentials.canReplace s credential) :
    LackOfAdministratorControlOverSecurity m s a v := by
  obtain ⟨credential, fixed⟩ := child
  exact ⟨feature, admin, needed, fun route => fixed.2.2 (replacement credential fixed route)⟩

/-- The browser control can be unsupported while a separate configuration
interface gives an administrator the required effective value. -/
theorem alternate_interface :
    ∃ (e : UI.Interaction Unit Bool) (m : SecurityAdministration Unit Unit Bool Bool),
      UnimplementedFeatureInUI e ∧ ¬ LackOfAdministratorControlOverSecurity m () () true := by
  let e : UI.Interaction Unit Bool := ⟨(), true, [], none, true, true, true, false, false, false, false⟩
  let m : SecurityAdministration Unit Unit Bool Bool := ⟨fun _ => True, fun _ _ => True, fun _ _ => True,
    fun _ _ _ => True, fun _ route value => route = value⟩
  exact ⟨e, m, by decide, available_route (route := true) trivial rfl⟩

/-- An independently established design principle can fail while the administrator
can still attain the value required of this feature. -/
theorem separate_design_failure :
    ∃ m : SecurityAdministration Unit Unit Bool Bool,
      SecureDesign.underPrinciple (Conventions.reportedRule "other security principle" .general
        (fun _ : Unit => [()])) () ∧ ¬ LackOfAdministratorControlOverSecurity m () () true := by
  let m : SecurityAdministration Unit Unit Bool Bool := ⟨fun _ => True, fun _ _ => True, fun _ _ => True,
    fun _ _ _ => True, fun _ route value => route = value⟩
  exact ⟨m, (SecureDesign.reported_iff _ _ _).mpr (by decide), available_route (route := true) trivial rfl⟩

/-- Fixed credentials alone do not identify the setting or environmental
requirement under review. The required value here can still be established. -/
theorem other_setting {credentials : HardCodedCredential S D C} {s}
    (fixed : UseOfHardCodedCredentials credentials s) (m : SecurityAdministration S A R V)
    {a v route} (available : m.available s a route) (effective : m.delivers s route v) :
    UseOfHardCodedCredentials credentials s ∧ ¬ LackOfAdministratorControlOverSecurity m s a v :=
  ⟨fixed, available_route available effective⟩

end CWE.AdministratorControl
