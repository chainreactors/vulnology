import Vulnology.CWE.DynamicallyManagedResource
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.CodeResourceAccess

theorem managed_to_lifecycle {a : CodeResourceAccess R} {managed : R → Prop} {r : R} {p : ResourceProtocol S E R}
    {initial : S} (bad : ImproperControlOfDynamicallyManagedCodeResources a managed r)
    (reached : managed r → a.unrestricted r → ∃ events final, TransitionSystem.Runs p.step initial events final ∧
      p.inScope final r ∧ (p.controlled final r → ¬ a.unrestricted r)) : ImproperResourceControl p initial := by
  obtain ⟨events,final,ran,scope,enforced⟩ := reached bad.1 bad.2
  exact ⟨events,final,ran,fun safe => enforced (safe r scope) bad.2⟩

end CWE.CodeResourceAccess
