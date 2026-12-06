import Vulnology.CWE.SphereTransferLifecycle

namespace VulnologyTests.Proofs.SphereTransferLifecycle

theorem case_669_to_664 : (
open CWE in ∀ {G A R B S E : Type} {m : SphereTransfer G A R B} {p : ResourceProtocol S E R} {initial : S} (bad : IncorrectResourceTransferBetweenSpheres m) (post : ∀ g a r b, m.granted g a r b → ∃ events final, TransitionSystem.Runs p.step initial events final ∧ p.inScope final r ∧ (p.controlled final r → m.control.intended true g a r b = some true)), ImproperResourceControl p initial
) :=
by intros; apply CWE.SphereTransfer.to_lifecycle <;> assumption

end VulnologyTests.Proofs.SphereTransferLifecycle
