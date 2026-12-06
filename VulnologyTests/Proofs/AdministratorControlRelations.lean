import Vulnology.CWE.AdministratorControlRelations

namespace VulnologyTests.Proofs.AdministratorControlRelations

theorem case_671_to_657 : (
open CWE CWE.AdministratorControl in ∀ {S A R V Artifact Failure : Type} {m : SecurityAdministration S A R V} {s a v} {assessment : Conventions.Assessment Artifact S Failure} {established : Conventions.Rule Artifact S Failure → Prop} {rule}, LackOfAdministratorControlOverSecurity m s a v → rule ∈ assessment.approved → established rule → (LackOfAdministratorControlOverSecurity m s a v → ∃ sites, rule.check assessment.artifact = .ok sites ∧ s ∈ sites) → ViolationOfSecureDesignPrinciples assessment established
) :=
CWE.AdministratorControl.to_657

theorem case_671_other_design_principle : (
open CWE CWE.AdministratorControl in ∃ m : SecurityAdministration Unit Unit Bool Bool, SecureDesign.underPrinciple (Conventions.reportedRule "other security principle" .general (fun _ : Unit => [()])) () ∧ ¬ LackOfAdministratorControlOverSecurity m () () true
) :=
CWE.AdministratorControl.separate_design_failure

theorem case_447_to_671 : (
open CWE CWE.AdministratorControl in ∀ {S A R V C Action : Type} {m : SecurityAdministration S A R V} {s a v} {e : UI.Interaction C Action}, UnimplementedFeatureInUI e → (e.security = true → m.usesSecurityFeature s) → m.administrator s a → m.needed s v → (m.CanSet s a v → e.implemented = true) → LackOfAdministratorControlOverSecurity m s a v
) :=
CWE.AdministratorControl.from_447

theorem case_447_alternate_admin_interface : (
open CWE CWE.AdministratorControl in ∃ (e : UI.Interaction Unit Bool) (m : SecurityAdministration Unit Unit Bool Bool), UnimplementedFeatureInUI e ∧ ¬ LackOfAdministratorControlOverSecurity m () () true
) :=
CWE.AdministratorControl.alternate_interface

theorem case_798_to_671 : (
open CWE CWE.AdministratorControl in ∀ {S A R V D C : Type} {m : SecurityAdministration S A R V} {s a v} {credentials : HardCodedCredential S D C}, UseOfHardCodedCredentials credentials s → m.usesSecurityFeature s → m.administrator s a → m.needed s v → (∀ credential, credentials.At s credential → m.CanSet s a v → credentials.canReplace s credential) → LackOfAdministratorControlOverSecurity m s a v
) :=
CWE.AdministratorControl.from_798

theorem case_798_other_admin_setting : (
open CWE CWE.AdministratorControl in ∀ {S A R V D C : Type} {credentials : HardCodedCredential S D C} {s}, UseOfHardCodedCredentials credentials s → ∀ (m : SecurityAdministration S A R V) {a v route}, m.available s a route → m.delivers s route v → UseOfHardCodedCredentials credentials s ∧ ¬ LackOfAdministratorControlOverSecurity m s a v
) :=
CWE.AdministratorControl.other_setting

end VulnologyTests.Proofs.AdministratorControlRelations
