import Vulnology.CWE.Decision
import Vulnology.CWE.CWE282OwnershipManagement

/-! CWE-283, Base. Required verification of the same critical resource is
missing or disagrees with actual ownership correctness. A present rejection
is not a missing check. Criticality and verification obligations are approved
independently; no access-time authorization or exploit is inferred. -/
namespace CWE

abbrev UnverifiedOwnership (m : CriticalOwnership Event Entity Resource) (event : Event) : Prop :=
  m.management.inScope event ∧ m.management.reached event ∧
    m.critical (m.management.target event) ∧ m.management.verificationRequired event ∧
      ¬ Decision.Correct (m.management.Proper event) (m.management.check event)

theorem unverifiedOwnership_implies_improperManagement
    {m : CriticalOwnership Event Entity Resource} {event}
    (h : UnverifiedOwnership m event) : ImproperOwnershipManagement m.management event :=
  ⟨h.1, h.2.1, Or.inr ⟨h.2.2.2.1, h.2.2.2.2⟩⟩

theorem correctOwnershipVerification_excludes_unverified
    {m : CriticalOwnership Event Entity Resource} {event}
    (correct : Decision.Correct (m.management.Proper event) (m.management.check event)) :
    ¬ UnverifiedOwnership m event :=
  fun h => h.2.2.2.2 correct

end CWE
