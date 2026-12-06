import Vulnology.CWE.AccessControl
import Vulnology.CWE.PrivilegeContextSwitch

/-! CWE-270, Base. Privilege management is wrong at an actual moment of a
switch between distinct contexts with different privileges or control spheres.
No drop, escalation, scalar hierarchy or completed switch is required. -/
namespace CWE

abbrev PrivilegeContextSwitchError
    {Context : Type v}
    (m : PrivilegeContextSwitch Event Context Moment Actor Privilege Capability) (event : Event) : Prop :=
  m.inScope event ∧ m.occurred event ∧ m.source event ≠ m.destination event ∧ m.DifferentAuthority event ∧
    ∃ moment actor, m.during event moment ∧ ImproperPrivilegeManagement (m.management event moment) actor

theorem correctContextSwitchManagement_excludes_defect
    {Context : Type v}
    {m : PrivilegeContextSwitch Event Context Moment Actor Privilege Capability} {event}
    (correct : ∀ moment, m.during event moment →
      (m.management event moment).actual = (m.management event moment).expected) :
    ¬ PrivilegeContextSwitchError m event := by
  rintro ⟨_, _, _, _, moment, actor, during, wrong⟩
  exact correctPrivilegeResult_excludes_improperPrivilegeManagement (correct moment during) actor wrong

end CWE
