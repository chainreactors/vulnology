import Vulnology.CWE.AllocatedResourceReference
import Vulnology.CWE.ResourceAllocationModel

namespace CWE.ReferenceReclamation

/-- An actual reference loss breaks CWE-400 when the same reachable
maintenance transition concerns a limited resource and its control contract
requires reclamation to remain possible at this boundary. -/
theorem uncontrolled_maintenance (m : ReferenceReclamation R T H) (r : R) (t : T)
    (c : LimitedResourceControl S E R) (history : List E) (before after : S) (event : E)
    (prior : TransitionSystem.Runs c.protocol.step c.initial history before) (step : c.protocol.step before event after)
    (maintenance : c.maintenance before event after r) (limited : c.limited r) (scope : c.protocol.inScope after r)
    (required : c.protocol.controlled after r → m.reclaimable r t none)
    (bad : MissingReferenceToActiveAllocatedResource m r t) : ImproperLimitedResourceControl c :=
  ⟨history, before, event, after, r, prior, step, Or.inr maintenance, limited, scope, fun ok => bad.2.2.2.2.1 (required ok)⟩

/-- A one-slot accounting policy admits at most one occupied slot in every
state. Losing a ticket does not by itself violate that separate bound. -/
abbrev capped : LimitedResourceControl Bool Unit Unit where
  protocol := ⟨fun _ _ after => after = true, fun _ _ => True, fun occupied _ => (if occupied then 1 else 0) ≤ 1⟩
  initial := false
  limited _ := True
  allocation _ _ after _ := after = true
  maintenance _ _ _ _ := True

theorem separately_capped (m : ReferenceReclamation Unit T H) (t : T) (bad : MissingReferenceToActiveAllocatedResource m () t) :
    MissingReferenceToActiveAllocatedResource m () t ∧ ¬ ImproperLimitedResourceControl capped := by
  refine ⟨bad, ?_⟩
  rintro ⟨_, _, _, after, _, _, _, _, _, _, failed⟩
  apply failed
  cases after <;> simp [capped]

end CWE.ReferenceReclamation
