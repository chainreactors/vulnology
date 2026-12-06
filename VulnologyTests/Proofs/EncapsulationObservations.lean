import Vulnology.CWE.EncapsulationObservations

namespace VulnologyTests.Proofs.EncapsulationObservations

theorem case_1061_interface_without_detail : (
open CWE CWE.Encapsulation in ∀ {R D M C : Type} (records : List R) (detail : R → Option (Detail D M))
    (client : R → C) (policy : Detail D M → C → Prop),
  (∀ r ∈ records, detail r = none) → ¬ InsufficientEncapsulation (Boundary.observed records detail client policy)
) :=
open CWE in fun records detail client policy hidden => Encapsulation.Boundary.permitted_observations (by
  intro r member d visible
  rw [hidden r member] at visible
  contradiction)

theorem case_1061_visible_public_detail : (
open CWE CWE.Encapsulation in ∀ {R D M C : Type} {records : List R} {detail : R → Option (Detail D M)}
    {client : R → C} {policy : Detail D M → C → Prop},
  (∀ r ∈ records, ∀ d, detail r = some d → ¬ policy d (client r)) →
  ¬ InsufficientEncapsulation (Boundary.observed records detail client policy)
) :=
@CWE.Encapsulation.Boundary.permitted_observations

end VulnologyTests.Proofs.EncapsulationObservations
