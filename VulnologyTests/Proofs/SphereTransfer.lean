import Vulnology.CWE.SphereTransfer

namespace VulnologyTests.Proofs.SphereTransfer

theorem case_669_existing_control : (
open CWE in ∀ {G A R B : Type} {m : SphereTransfer G A R B} (already : ∀ g a r b, m.crossed r → m.control.provided true g a r b → m.control.provided false g a r b), ¬ IncorrectResourceTransferBetweenSpheres m
) :=
by intros; apply CWE.SphereTransfer.no_new_control <;> assumption

end VulnologyTests.Proofs.SphereTransfer
