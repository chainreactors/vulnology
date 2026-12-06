import Vulnology.CWE.StorageMediumModel
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.StorageMediumModel__CWE664ResourceControl

theorem case_922_to_664_lifecycle_control : (
open CWE in ∀ {S I C R H A Event : Type} (m : StorageAccessControl S I C R H A) (p : ResourceProtocol S Event R)
    (initial state : S),
    (∃ trace, TransitionSystem.Runs p.step initial trace state) → InsecureSensitiveStorage m state →
    (∀ c r, m.disclosure.handling.Present state c (.stored r) →
      m.disclosure.handling.sensitive (m.disclosure.handling.information state) → p.inScope state r) →
    (∀ c r a, m.disclosure.handling.Present state c (.stored r) → p.controlled state r →
      m.disclosure.canObserve a (.stored r) c → m.disclosure.canRecover a c (m.disclosure.handling.information state) →
      m.disclosure.authorized a (m.disclosure.handling.information state)) →
    (∀ r a, p.controlled state r → m.canWriteOrErase a r → m.authorizedWrite a r) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial state reached wrong => by
  intro scope read write
  obtain ⟨carrier,r,present,sensitive,access⟩ := wrong
  apply p.loss_at reached (scope carrier r present sensitive)
  intro controlled
  rcases access with ⟨actor,denied,seen,recovered⟩ | ⟨actor,denied,modified⟩
  · exact denied (read carrier r actor present controlled seen recovered)
  · exact denied (write r actor controlled modified)

end VulnologyTests.Proofs.StorageMediumModel__CWE664ResourceControl
