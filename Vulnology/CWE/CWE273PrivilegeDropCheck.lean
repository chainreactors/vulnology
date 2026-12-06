import Vulnology.CWE.Decision
import Vulnology.CWE.PrivilegeDropCheck

/-! CWE-273, Base. A real drop attempt has no success check, or its check
disagrees with the approved resulting authority. Missing checks are weaknesses
even when the drop succeeded. A correctly detected failed drop is distinct from
incorrect subsequent handling and from passing control before dropping. -/
namespace CWE

abbrev ImproperPrivilegeDropCheck (m : PrivilegeDropCheck Attempt Capability) (attempt : Attempt) : Prop :=
  m.inScope attempt ∧ m.attempted attempt ∧ ¬ Decision.Correct (m.Succeeded attempt) (m.check attempt)

theorem correctPrivilegeDropCheck_excludes_defect
    {m : PrivilegeDropCheck Attempt Capability} {attempt}
    (correct : Decision.Correct (m.Succeeded attempt) (m.check attempt)) :
    ¬ ImproperPrivilegeDropCheck m attempt :=
  fun h => h.2.2 correct

end CWE
