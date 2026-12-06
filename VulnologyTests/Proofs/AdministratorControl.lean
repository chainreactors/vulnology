import Vulnology.CWE.AdministratorControl

namespace VulnologyTests.Proofs.AdministratorControl

theorem case_671_environmental_requirement : (
open CWE CWE.AdministratorControl in ∀ {S A R V : Type} (m : SecurityAdministration S A R V) (s : S) (a : A) (v : V), LackOfAdministratorControlOverSecurity m s a v ↔ m.usesSecurityFeature s ∧ m.administrator s a ∧ m.needed s v ∧ ¬ ∃ route, m.available s a route ∧ m.delivers s route v
) :=
fun _ _ _ _ => Iff.rfl

theorem case_671_alternative_route : (
open CWE CWE.AdministratorControl in ∀ {S A R V : Type} {m : SecurityAdministration S A R V} {s a v route}, m.available s a route → m.delivers s route v → ¬ LackOfAdministratorControlOverSecurity m s a v
) :=
CWE.AdministratorControl.available_route

theorem case_671_other_requirement : (
open CWE CWE.AdministratorControl in ∀ {S A R V : Type} {m : SecurityAdministration S A R V} {s a v}, (¬ m.needed s v) → ¬ LackOfAdministratorControlOverSecurity m s a v
) :=
CWE.AdministratorControl.other_requirement

end VulnologyTests.Proofs.AdministratorControl
