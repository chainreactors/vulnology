import Vulnology.CWE.AccessControl
import Vulnology.CWE.PrivilegeAssignment

/-! CWE-266, Base. Actual assignment of privileges gives the same actor an
unintended sphere of control. Irrelevant representation changes are excluded
by the existing downstream sphere comparison. Excess and lost control count. -/
namespace CWE

abbrev IncorrectPrivilegeAssignment (m : PrivilegeAssignment Actor Privilege Capability) (actor : Actor) : Prop :=
  m.occurred actor ∧ m.management.operation = .assign ∧ ImproperPrivilegeManagement m.management actor

theorem incorrectPrivilegeAssignment_implies_improperManagement
    {m : PrivilegeAssignment Actor Privilege Capability} {actor}
    (h : IncorrectPrivilegeAssignment m actor) : ImproperPrivilegeManagement m.management actor := h.2.2

theorem correctPrivilegeAssignment_excludes_defect
    {m : PrivilegeAssignment Actor Privilege Capability} (correct : m.management.actual = m.management.expected)
    (actor) : ¬ IncorrectPrivilegeAssignment m actor :=
  fun h => correctPrivilegeResult_excludes_improperPrivilegeManagement correct actor h.2.2

end CWE
