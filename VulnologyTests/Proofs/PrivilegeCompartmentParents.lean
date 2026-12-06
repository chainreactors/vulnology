import Vulnology.CWE.PrivilegeCompartmentParents

namespace VulnologyTests.Proofs.PrivilegeCompartmentParents

theorem case_653_recognized_design : (
open CWE in ∀ {O U D R K A S : Type} (m : PrivilegeCompartments O U D R K) {o} (a : Conventions.Assessment A S Empty) (established : Conventions.Rule A S Empty → Prop) (sites : A → List S), PrivilegeCompartments.principle sites ∈ a.approved → established (PrivilegeCompartments.principle sites) → (∀ low high r k, m.contrast o low high r k → m.breach o low high r k → ∃ site, site ∈ sites a.artifact) → ImproperIsolationOrCompartmentalization m o → ViolationOfSecureDesignPrinciples a established
) :=
by apply CWE.PrivilegeCompartments.established_design

theorem case_653_unselected_design : (
open CWE in ∀ {A S F : Type} (a : Conventions.Assessment A S F) (established), (∀ rule ∈ a.approved, ¬ established rule) → ImproperIsolationOrCompartmentalization PrivilegeCompartments.sharedPlacement () ∧ ¬ ViolationOfSecureDesignPrinciples a established
) :=
by apply CWE.PrivilegeCompartments.unselected_design

theorem case_653_required_protection : (
open CWE in ∀ {O S D R K T C : Type} (m : PrivilegeCompartments O S D R K) {o} (p : Protection O T C) {t}, p.required o t → (p.Covered o t → ∀ a b r k, m.contrast o a b r k → m.requiresDistinct o a b → m.owner o a ≠ m.owner o b) → (p.Covered o t → ∀ a b r k, m.contrast o a b r k → ¬ m.authority.provided o (m.owner o a) a r k) → ImproperIsolationOrCompartmentalization m o → ProtectionMechanismFailure p o t
) :=
by apply CWE.PrivilegeCompartments.protection_shortfall

theorem case_653_separately_covered_threat : (
open CWE in ImproperIsolationOrCompartmentalization PrivilegeCompartments.sharedPlacement () ∧ ¬ ProtectionMechanismFailure (Protection.single (fun _ : Unit => True) (fun _ => True) (fun _ => True)) () ()
) :=
by apply CWE.PrivilegeCompartments.separately_covered_threat

end VulnologyTests.Proofs.PrivilegeCompartmentParents
