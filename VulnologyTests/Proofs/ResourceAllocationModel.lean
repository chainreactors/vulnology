import Vulnology.CWE.ResourceAllocationModel

namespace VulnologyTests.Proofs.ResourceAllocationModel

theorem case_400_to_664_refinement : (
open CWE in ∀ {State Event Resource : Type}
  {m : LimitedResourceControl State Event Resource},
  ImproperLimitedResourceControl m → ImproperResourceControl m.protocol m.initial
) :=
@CWE.limitedControlFailure_implies_664

theorem case_770_to_400_refinement : (
open CWE in ∀ {State Event Resource Actor Site Dimension Candidate : Type}
  {m : AllocationRestriction State Event Resource Actor Site Dimension Candidate},
  (∀ (before : State) (event : Event) (after : State) (resource : Resource) (actor : Actor) (site : Site)
      (dimension : Dimension) (bound : Nat),
      m.control.protocol.step before event after →
        m.control.allocation before event after resource →
          m.allocatesFor before event after resource actor site →
            m.required site actor resource dimension bound →
              ¬EffectiveAppliedRestriction m before event after site actor resource dimension bound →
                ¬m.control.protocol.controlled after resource) →
    AllocationWithoutIntendedLimits m → ImproperLimitedResourceControl m.control
) :=
@CWE.allocationWithoutLimits_implies_400

end VulnologyTests.Proofs.ResourceAllocationModel
