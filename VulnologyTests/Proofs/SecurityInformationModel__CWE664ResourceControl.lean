import Vulnology.CWE.SecurityInformationModel
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.SecurityInformationModel__CWE664ResourceControl

theorem case_221_to_664_lifecycle_control : (
open CWE in ∀ {S I U Event : Type} (m : SecurityInformationLoss S I U) (p : ResourceProtocol S Event I)
    (initial state : S),
    (∃ trace, TransitionSystem.Runs p.step initial trace state) → InformationLossOrOmission m state →
    (∀ i u, m.recording.important state i → m.used state i u → p.inScope state i) →
    (∀ i u, m.used state i u → p.controlled state i → m.recording.recorded state i ∧ ¬ m.improperlyRecorded state i) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial state reached wrong => by
  intro scope contract
  obtain ⟨_,i,u,important,broken,used,_⟩ := wrong
  apply p.loss_at reached (scope i u important used)
  intro controlled
  obtain ⟨recorded,proper⟩ := contract i u used controlled
  exact broken.elim (fun absent => absent recorded) proper

end VulnologyTests.Proofs.SecurityInformationModel__CWE664ResourceControl
