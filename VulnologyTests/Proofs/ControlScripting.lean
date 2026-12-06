import Vulnology.CWE.ControlScripting

namespace VulnologyTests.Proofs.ControlScripting

theorem case_623_class_wide : (
open CWE CWE.ControlScripting in UnsafeActiveXControlMarkedSafeForScripting marked.model () ()
) :=
by decide

theorem case_623_interface : (
open CWE CWE.ControlScripting in let t : Target String := .interface "edition"; let a := {marked with target := t, designation := some t}; UnsafeActiveXControlMarkedSafeForScripting a.model () ()
) :=
by decide

theorem case_623_unrestricted : (
open CWE CWE.ControlScripting in let a := {marked with restricted := false}; ¬ UnsafeActiveXControlMarkedSafeForScripting a.model () ()
) :=
by decide

theorem case_623_excluded : (
open CWE CWE.ControlScripting in let a := {marked with included := false}; ¬ UnsafeActiveXControlMarkedSafeForScripting a.model () ()
) :=
by decide

theorem case_623_not_control : (
open CWE CWE.ControlScripting in let a := {marked with control := false}; ¬ UnsafeActiveXControlMarkedSafeForScripting a.model () ()
) :=
by decide

theorem case_623_unmarked : (
open CWE CWE.ControlScripting in let a := {marked with designation := none}; ¬ UnsafeActiveXControlMarkedSafeForScripting a.model () ()
) :=
by decide

theorem case_623_different_target : (
open CWE CWE.ControlScripting in let a := {marked with target := .interface "other"}; ¬ UnsafeActiveXControlMarkedSafeForScripting a.model () ()
) :=
by decide

end VulnologyTests.Proofs.ControlScripting
