import Vulnology.CWE.ControlScripting
import Vulnology.CWE.BrowserControlMethod

namespace CWE.ControlScripting

theorem denied_member : let a := {BrowserControl.differentZone with capabilities := {APICapability.exposed with admitted := false}}
    UnsafeActiveXControlMarkedSafeForScripting marked.model () () ∧ ¬ ExposedUnsafeActiveXMethod a.model APICapability.request := by decide

theorem unmarked_member : let a := {marked with designation := none}
    ExposedUnsafeActiveXMethod BrowserControl.differentZone.model APICapability.request ∧
      ¬ UnsafeActiveXControlMarkedSafeForScripting a.model () () := by decide

def Cooccurs {R C M A I S : Type} (labels : Designations R C I) (host : BrowserControl.Hosting R C M A S)
    (q : APICapability.Request R C M A) : Prop :=
  UnsafeActiveXControlMarkedSafeForScripting labels q.run q.api ∧ ExposedUnsafeActiveXMethod host q

theorem shared_exposure : Cooccurs marked.model BrowserControl.differentZone.model APICapability.request := by
  change UnsafeActiveXControlMarkedSafeForScripting marked.model () () ∧
    ExposedUnsafeActiveXMethod BrowserControl.differentZone.model APICapability.request
  exact ⟨by decide,by decide⟩

end CWE.ControlScripting
