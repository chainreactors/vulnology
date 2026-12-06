import VulnologyExamples.ReferenceCountExamples
import Vulnology.Mod.ResourceLifetime

namespace CWE.ReferenceCountExamples

/-- A completed count operation with no release, expired lifetime, or subsequent
use. An actual counting defect cannot create any of those independent facts. -/
def countOnly : ResourceHistory Nat Nat where
  before := Nat.lt
  irreflexive := Nat.lt_irrefl
  transitive := Nat.lt_trans
  inScope := fun resource _ => resource = 1
  acquired := fun resource moment => resource = 1 ∧ moment = 0
  lifetimeEnded := fun _ _ => False
  released := fun _ _ => False
  expired := fun _ _ => False
  revoked := fun _ _ => False
  operates := fun resource moment => resource = 1 ∧ moment = 1

def noReleaseDue : ResourceRelease Nat Nat := ⟨countOnly, fun _ _ => False, fun _ _ => False⟩

theorem zero_count_does_not_establish_operation_after_release :
    ImproperReferenceCountUpdate prematureZero.model ∧ ¬ OperationAfterRelease countOnly 1 1 := by
  refine ⟨premature_zero, ?_⟩
  rintro ⟨_, _, _, _, released | expired | revoked⟩
  · exact released
  · exact expired
  · exact revoked

theorem excess_count_does_not_establish_missing_release :
    ImproperReferenceCountUpdate excessiveIncrement.model ∧
      ¬ MissingResourceRelease noReleaseDue 1 1 := by
  refine ⟨excessive_increment, ?_⟩
  rintro ⟨_, due, _⟩
  exact due

end CWE.ReferenceCountExamples
