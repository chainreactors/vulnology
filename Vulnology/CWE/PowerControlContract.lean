import Vulnology.CWE.PowerConsumption
import Vulnology.CWE.ResourceAllocationModel

namespace CWE.PowerRestriction

theorem limited_control (m : PowerRestriction C W U) (c : C) (control : LimitedResourceControl S E R)
    (history : List E) (before after : S) (event : E) (r : R)
    (ran : TransitionSystem.Runs control.protocol.step control.initial history before)
    (step : control.protocol.step before event after)
    (usesPower : control.allocation before event after r ∨ control.maintenance before event after r)
    (limited : m.Constrained c → control.limited r) (scope : control.protocol.inScope after r)
    (aligned : control.protocol.controlled after r → ¬ m.Fails c)
    (bad : ImproperRestrictionOfPowerConsumption m c) : ImproperLimitedResourceControl control :=
  ⟨history, before, event, after, r, ran, step, usesPower, limited bad.2.1, scope, fun ok => aligned ok bad.2.2⟩

/-- A metered environment can have uninterrupted power and a binding cost
contract. A separate parent policy that only tracks physically scarce supply
does not classify that resource as limited. -/
theorem financial_without_physical_limit :
    ∃ (m : PowerRestriction Unit Unit Nat) (b : LimitedResourceControl Unit Unit Unit),
      ImproperRestrictionOfPowerConsumption m () ∧ m.autoReplenishes () ∧ ¬ ImproperLimitedResourceControl b := by
  let m : PowerRestriction Unit Unit Nat := ⟨fun _ => True, fun _ => False, fun _ => True, fun _ => True,
    fun _ => False, fun _ => False, fun _ _ => True, fun _ _ => 2, fun _ amount => amount ≤ 1⟩
  let b : LimitedResourceControl Unit Unit Unit := ⟨⟨fun _ _ _ => True, fun _ _ => True, fun _ _ => True⟩, (),
    fun _ => False, fun _ _ _ _ => True, fun _ _ _ _ => True⟩
  refine ⟨m, b, ⟨trivial, Or.inr trivial, Or.inr ⟨(), trivial, by decide⟩⟩, trivial, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, _, f, _⟩
  exact f

end CWE.PowerRestriction
