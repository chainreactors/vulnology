import Vulnology.CWE.ControlScriptingPeer

namespace VulnologyTests.Proofs.ControlScriptingPeer

theorem case_623_no_exposed_member : (
open CWE CWE.ControlScripting in let a := {BrowserControl.differentZone with capabilities := {APICapability.exposed with admitted := false}}; UnsafeActiveXControlMarkedSafeForScripting marked.model () () ∧ ¬ ExposedUnsafeActiveXMethod a.model APICapability.request
) :=
CWE.ControlScripting.denied_member

theorem case_623_exposed_without_mark : (
open CWE CWE.ControlScripting in let a := {marked with designation := none}; ExposedUnsafeActiveXMethod BrowserControl.differentZone.model APICapability.request ∧ ¬ UnsafeActiveXControlMarkedSafeForScripting a.model () ()
) :=
CWE.ControlScripting.unmarked_member

theorem case_623_both_at_same_control : (
open CWE CWE.ControlScripting in Cooccurs marked.model BrowserControl.differentZone.model APICapability.request
) :=
CWE.ControlScripting.shared_exposure

end VulnologyTests.Proofs.ControlScriptingPeer
