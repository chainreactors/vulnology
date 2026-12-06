import Vulnology.CWE.CWE732CriticalResourcePermissions

/-! CWE-276, Base. Follow the official description's installation/file/write
scope, retaining the catalogue's warning that its name is broader. The same
installed file is writable by every actor, including an unintended writer. -/
namespace CWE

abbrev IncorrectDefaultPermissions
    (m : InstallationPermissions Event Actor Resource Action) (event : Event) : Prop :=
  m.assignment.inScope event ∧ m.assignment.occurred event ∧
    m.assignment.phase event = .installation ∧ m.installedFile event (m.assignment.target event) ∧
      ∃ action, m.modifies action ∧
        (∀ actor, m.assignment.actual event actor (m.assignment.target event) action) ∧
          ∃ actor, ¬ m.assignment.intended event actor (m.assignment.target event) action

end CWE
