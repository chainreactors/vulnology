import Vulnology.CWE.Decision
import Vulnology.CWE.OwnershipManagement

/-! CWE-282, Class. A real ownership assignment is wrong, or a required
verification is absent/incorrect. Detecting a wrong assignment does not repair
the assignment. Correctly rejecting existing wrong ownership is not itself a
management error when no assignment took place at this occurrence. -/
namespace CWE

abbrev ImproperOwnershipManagement
    (m : OwnershipManagement Event Entity Resource) (event : Event) : Prop :=
  m.inScope event ∧ m.reached event ∧
    ((m.assigned event ∧ ¬ m.Proper event) ∨
      (m.verificationRequired event ∧ ¬ Decision.Correct (m.Proper event) (m.check event)))

theorem correctOwnershipManagement_excludes_defect
    {m : OwnershipManagement Event Entity Resource} {event}
    (assignment : m.assigned event → m.Proper event)
    (verification : m.verificationRequired event → Decision.Correct (m.Proper event) (m.check event)) :
    ¬ ImproperOwnershipManagement m event := by
  rintro ⟨_, _, (⟨assigned, wrong⟩ | ⟨required, wrong⟩)⟩
  · exact wrong (assignment assigned)
  · exact wrong (verification required)

end CWE
