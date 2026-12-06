import Vulnology.CWE.PrivilegeCompartments
import Vulnology.CWE.SecureDesignPrinciples
import Vulnology.CWE.ProtectionMechanism

namespace CWE.PrivilegeCompartments

def principle (sites : A → List S) := Conventions.reportedRule "privilege compartmentalization" .general sites

theorem established_design (m : PrivilegeCompartments O U D R K) {o} (a : Conventions.Assessment A S Empty)
    (established : Conventions.Rule A S Empty → Prop) (sites : A → List S)
    (approved : principle sites ∈ a.approved) (recognized : established (principle sites))
    (reports : ∀ low high r k, m.contrast o low high r k → m.breach o low high r k → ∃ site, site ∈ sites a.artifact)
    (weak : ImproperIsolationOrCompartmentalization m o) : ViolationOfSecureDesignPrinciples a established := by
  obtain ⟨lo,hi,r,k,different,boundary⟩ := weak
  obtain ⟨site,seen⟩ := reports lo hi r k different boundary
  exact ⟨_,approved,recognized,(Conventions.reportedRule_violated_iff _ _ _ _).mpr (List.ne_nil_of_mem seen)⟩

theorem protection_shortfall (m : PrivilegeCompartments O S D R K) {o} (p : Protection O T C) {t}
    (needed : p.required o t)
    (placement : p.Covered o t → ∀ a b r k, m.contrast o a b r k → m.requiresDistinct o a b → m.owner o a ≠ m.owner o b)
    (authority : p.Covered o t → ∀ a b r k, m.contrast o a b r k → ¬ m.authority.provided o (m.owner o a) a r k)
    (weak : ImproperIsolationOrCompartmentalization m o) : ProtectionMechanismFailure p o t :=
  ⟨needed,fun covered => confined m (placement covered) (authority covered) weak⟩

theorem unselected_design (a : Conventions.Assessment A S F) (established)
    (outside : ∀ rule ∈ a.approved, ¬ established rule) :
    ImproperIsolationOrCompartmentalization sharedPlacement () ∧ ¬ ViolationOfSecureDesignPrinciples a established :=
  ⟨shared_boundary_without_use.1, SecureDesign.unestablished_rules _ _ outside⟩

theorem separately_covered_threat : ImproperIsolationOrCompartmentalization sharedPlacement () ∧
    ¬ ProtectionMechanismFailure (Protection.single (fun _ : Unit => True) (fun _ => True) (fun _ => True)) () () := by
  refine ⟨shared_boundary_without_use.1,?_⟩
  exact Protection.effective (c := ()) trivial trivial trivial

end CWE.PrivilegeCompartments
