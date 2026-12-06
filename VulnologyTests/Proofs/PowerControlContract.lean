import Vulnology.CWE.PowerControlContract

namespace VulnologyTests.Proofs.PowerControlContract

theorem case_920_limited_resource_parent : (
∀ {C W U S E R : Type} (m : CWE.PowerRestriction C W U) (c : C) (control : CWE.LimitedResourceControl S E R) (history : List E) (before after : S) (event : E) (r : R), TransitionSystem.Runs control.protocol.step control.initial history before → control.protocol.step before event after → control.allocation before event after r ∨ control.maintenance before event after r → (m.Constrained c → control.limited r) → control.protocol.inScope after r → (control.protocol.controlled after r → ¬m.Fails c) → CWE.ImproperRestrictionOfPowerConsumption m c → CWE.ImproperLimitedResourceControl control
) :=
@CWE.PowerRestriction.limited_control

theorem case_920_metered_supply_boundary : (
∃ (m : CWE.PowerRestriction Unit Unit Nat) (b : CWE.LimitedResourceControl Unit Unit Unit), CWE.ImproperRestrictionOfPowerConsumption m () ∧ m.autoReplenishes () ∧ ¬CWE.ImproperLimitedResourceControl b
) :=
@CWE.PowerRestriction.financial_without_physical_limit

end VulnologyTests.Proofs.PowerControlContract
