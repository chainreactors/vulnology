import Vulnology.CWE.ThreadDataPublication

namespace VulnologyTests.Proofs.ThreadDataPublication

theorem case_567_actual_peer_access : (
open CWE in open ThreadDataPublication in ∀ {V : Type} (v : V) (actor : Bool), ∃ tr final, TransitionSystem.Runs (protocol V).step initial tr final ∧ data.Access (protocol V) final () actor (!actor)
) :=
@CWE.ThreadDataPublication.reachable

end VulnologyTests.Proofs.ThreadDataPublication
