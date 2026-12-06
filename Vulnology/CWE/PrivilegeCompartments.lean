import Vulnology.CWE.ControlSphereModel

namespace CWE

/-- The reviewed pair belongs to the same isolation boundary. Each subject can
stand for a function, process, or resource. Its required rights are independent
of both its actual domain and the rights effectively provided there. -/
structure PrivilegeCompartments (Occurrence Subject Domain Resource Right : Type) where
  paired : Occurrence → Subject → Subject → Prop
  owner : Occurrence → Subject → Domain
  requiresDistinct : Occurrence → Subject → Subject → Prop
  authority : ControlSphereExposure Occurrence Domain Subject Resource Right

namespace PrivilegeCompartments

def contrast (m : PrivilegeCompartments O S D R K) (o : O) (low high : S) (r : R) (k : K) : Prop :=
  low ≠ high ∧ m.paired o low high ∧
    m.authority.intended o (m.owner o low) low r k = some false ∧
    m.authority.intended o (m.owner o high) high r k = some true

def breach (m : PrivilegeCompartments O S D R K) (o : O) (low high : S) (r : R) (k : K) : Prop :=
  (m.requiresDistinct o low high ∧ m.owner o low = m.owner o high) ∨
    m.authority.provided o (m.owner o low) low r k

end PrivilegeCompartments

def ImproperIsolationOrCompartmentalization (m : PrivilegeCompartments O S D R K) (o : O) : Prop :=
  ∃ low high r k, m.contrast o low high r k ∧ m.breach o low high r k

namespace PrivilegeCompartments

theorem equal_rights (m : PrivilegeCompartments O S D R K) {o}
    (same : ∀ a b, m.paired o a b → ∀ r k,
      m.authority.intended o (m.owner o a) a r k = m.authority.intended o (m.owner o b) b r k) :
    ¬ ImproperIsolationOrCompartmentalization m o := by
  rintro ⟨a,b,r,k,⟨_,pair,denied,granted⟩,_⟩
  have impossible := denied.symm.trans ((same a b pair r k).trans granted)
  cases impossible

theorem confined (m : PrivilegeCompartments O S D R K) {o}
    (separate : ∀ a b r k, m.contrast o a b r k → m.requiresDistinct o a b → m.owner o a ≠ m.owner o b)
    (restricted : ∀ a b r k, m.contrast o a b r k → ¬ m.authority.provided o (m.owner o a) a r k) :
    ¬ ImproperIsolationOrCompartmentalization m o := by
  rintro ⟨a,b,r,k,different,⟨duty,same⟩ | provision⟩
  · exact separate a b r k different duty same
  · exact restricted a b r k different provision

theorem exposed_right {m : PrivilegeCompartments O S D R K} {o a b r k}
    (different : m.contrast o a b r k) (provided : m.authority.provided o (m.owner o a) a r k) :
    ImproperIsolationOrCompartmentalization m o ∧ ExposureOfResourceToWrongSphere m.authority o :=
  ⟨⟨a,b,r,k,different,Or.inr provided⟩, actual_unintended_provision_is_668 provided different.2.2.1⟩

/-- Distinct authority requirements can mandate different protection domains
even before a crossing has been observed. -/
def sharedPlacement : PrivilegeCompartments Unit Bool Unit Unit Unit :=
  ⟨fun _ _ _ => True, fun _ _ => (), fun _ _ _ => True,
    ⟨fun _ _ _ _ _ => False, fun _ _ subject _ _ => some subject⟩⟩

theorem shared_boundary_without_use : ImproperIsolationOrCompartmentalization sharedPlacement () ∧
    ¬ ExposureOfResourceToWrongSphere sharedPlacement.authority () := by
  refine ⟨⟨false,true,(),(),⟨Bool.noConfusion,trivial,rfl,rfl⟩,Or.inl ⟨trivial,rfl⟩⟩,?_⟩
  exact no_actual_provision_excludes_668 (fun _ _ _ _ h => h)

end PrivilegeCompartments
end CWE
