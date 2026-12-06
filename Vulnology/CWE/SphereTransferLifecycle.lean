import Vulnology.CWE.SphereTransfer
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.SphereTransfer

theorem to_lifecycle {m : SphereTransfer G A R B} {p : ResourceProtocol S E R} {initial : S}
    (bad : IncorrectResourceTransferBetweenSpheres m)
    (post : ∀ g a r b, m.granted g a r b → ∃ events final, TransitionSystem.Runs p.step initial events final ∧
      p.inScope final r ∧ (p.controlled final r → m.control.intended true g a r b = some true)) :
    ImproperResourceControl p initial := by
  obtain ⟨_,g,a,r,b,grant⟩ := bad
  obtain ⟨events,s,ran,scope,intent⟩ := post g a r b grant
  refine ⟨events,s,ran,fun safe => ?_⟩
  have denied := grant.2.2.2
  rw [intent (safe r scope)] at denied
  cases denied

end CWE.SphereTransfer
