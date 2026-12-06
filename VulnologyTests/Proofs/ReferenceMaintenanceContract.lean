import Vulnology.CWE.ReferenceMaintenanceContract

namespace VulnologyTests.Proofs.ReferenceMaintenanceContract

theorem case_771_limited_maintenance_contract : (
∀ {R T H S E : Type} (m : CWE.ReferenceReclamation R T H) (r : R) (t : T) (c : CWE.LimitedResourceControl S E R) (history : List E) (before after : S) (event : E), TransitionSystem.Runs c.protocol.step c.initial history before → c.protocol.step before event after → c.maintenance before event after r → c.limited r → c.protocol.inScope after r → (c.protocol.controlled after r → m.reclaimable r t none) → CWE.MissingReferenceToActiveAllocatedResource m r t → CWE.ImproperLimitedResourceControl c
) :=
@CWE.ReferenceReclamation.uncontrolled_maintenance

theorem case_771_separately_capped : (
∀ {T H : Type} (m : CWE.ReferenceReclamation Unit T H) (t : T), CWE.MissingReferenceToActiveAllocatedResource m () t → CWE.MissingReferenceToActiveAllocatedResource m () t ∧ ¬ CWE.ImproperLimitedResourceControl CWE.ReferenceReclamation.capped
) :=
@CWE.ReferenceReclamation.separately_capped

end VulnologyTests.Proofs.ReferenceMaintenanceContract
