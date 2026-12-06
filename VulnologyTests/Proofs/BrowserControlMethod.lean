import Vulnology.CWE.BrowserControlMethod

namespace VulnologyTests.Proofs.BrowserControlMethod

theorem case_618_other_zone : (
open CWE CWE.BrowserControl in ExposedUnsafeActiveXMethod differentZone.model APICapability.request
) :=
by decide

theorem case_618_desktop : (
open CWE CWE.BrowserControl in let a := {differentZone with browser := false}; ¬ ExposedUnsafeActiveXMethod a.model APICapability.request
) :=
by decide

theorem case_618_other_control : (
open CWE CWE.BrowserControl in let a := {differentZone with control := false}; ¬ ExposedUnsafeActiveXMethod a.model APICapability.request
) :=
by decide

theorem case_618_same_sphere : (
open CWE CWE.BrowserControl in let a := {differentZone with spheres := ["page","catalog"]}; ¬ ExposedUnsafeActiveXMethod a.model APICapability.request
) :=
by decide

theorem case_618_unlisted : (
open CWE CWE.BrowserControl in let a := {differentZone with capabilities := {differentZone.capabilities with listed := false}}; ¬ ExposedUnsafeActiveXMethod a.model APICapability.request
) :=
by decide

theorem case_618_ordinary : (
open CWE CWE.BrowserControl in let a := {differentZone with capabilities := {differentZone.capabilities with dangerous := false}}; ¬ ExposedUnsafeActiveXMethod a.model APICapability.request
) :=
by decide

theorem case_618_denied : (
open CWE CWE.BrowserControl in let a := {differentZone with capabilities := {differentZone.capabilities with admitted := false}}; ¬ ExposedUnsafeActiveXMethod a.model APICapability.request
) :=
by decide

theorem case_618_authorized : (
open CWE CWE.BrowserControl in let a := {differentZone with capabilities := {differentZone.capabilities with permitted := true}}; ¬ ExposedUnsafeActiveXMethod a.model APICapability.request
) :=
by decide

theorem case_618_inside_interface : (
open CWE CWE.BrowserControl in let a := {differentZone with capabilities := {differentZone.capabilities with outside := false}}; ¬ ExposedUnsafeActiveXMethod a.model APICapability.request
) :=
by decide

theorem case_618_to_749 : (
open CWE CWE.BrowserControl in ∀ {R I M A S : Type} {m : Hosting R I M A S} {q}, ExposedUnsafeActiveXMethod m q → ExposedDangerousMethodOrFunction m.api q
) :=
CWE.BrowserControl.to_749

theorem case_618_other_api : (
open CWE CWE.BrowserControl in let a := {differentZone with browser := false}; ExposedDangerousMethodOrFunction a.capabilities.model APICapability.request ∧ ¬ ExposedUnsafeActiveXMethod a.model APICapability.request
) :=
CWE.BrowserControl.other_api

theorem case_618_uninvoked : (
open CWE CWE.BrowserControl in ExposedUnsafeActiveXMethod differentZone.model APICapability.request ∧ ¬ ExploitedAccessControl differentZone.capabilities.model.access (fun _ => False) APICapability.request
) :=
CWE.BrowserControl.no_invocation

end VulnologyTests.Proofs.BrowserControlMethod
