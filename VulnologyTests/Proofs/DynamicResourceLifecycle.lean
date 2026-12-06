import Vulnology.CWE.DynamicResourceLifecycle

namespace VulnologyTests.Proofs.DynamicResourceLifecycle

theorem case_913_to_664 : (
open CWE in ∀ {S E R : Type} {a : CodeResourceAccess R} {managed : R → Prop} {r : R} {p : ResourceProtocol S E R} {initial : S} (bad : ImproperControlOfDynamicallyManagedCodeResources a managed r) (reached : managed r → a.unrestricted r → ∃ events final, TransitionSystem.Runs p.step initial events final ∧ p.inScope final r ∧ (p.controlled final r → ¬ a.unrestricted r)), ImproperResourceControl p initial
) :=
fun bad reached => CWE.CodeResourceAccess.managed_to_lifecycle bad reached

end VulnologyTests.Proofs.DynamicResourceLifecycle
