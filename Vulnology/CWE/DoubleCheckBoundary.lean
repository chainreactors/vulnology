import Vulnology.CWE.DoubleCheckedLocking
import Vulnology.CWE.DoubleCheckDiscipline

namespace CWE.InitializationPlan

/-- A readiness observation can be visible before the abstract value is ready
for consumption. The event and postcondition are semantic observations only. -/
inductive Observation where | empty | usedBeforeReady
  deriving DecidableEq

inductive Visibility : Observation → Unit → Observation → Prop where
  | observed : Visibility .empty () .usedBeforeReady

def visibilityProtocol : SynchronizationProtocol Observation Unit Unit Unit where
  step := Visibility
  inScope _ := True
  shared _ := True
  requiresExclusive _ := False
  requiresCoordination _ := True
  overlaps _ _ _ _ := False
  used s _ _ := s = .usedBeforeReady
  attempted _ _ _ := True
  coordinated s _ := s ≠ .usedBeforeReady

theorem observed_insufficient : DoubleCheckedLocking (.doubleCheck () ()) visibilityProtocol .empty () :=
  ⟨⟨(), rfl⟩, trivial, trivial, trivial, [()], .usedBeforeReady,
    .cons Visibility.observed (.nil _), ⟨(), rfl⟩, fun h => h rfl⟩

/-- The same resource observation does not establish a breach of some other
lock contract. The independent lock protects its own critical section. -/
def independentDiscipline : LockingDiscipline Observation Unit Unit Unit where
  step := Visibility
  inScope _ := True
  involved _ _ _ := True
  controlled _ _ _ := True
  unexpected _ _ _ := False

theorem independent_discipline_boundary :
    DoubleCheckedLocking (.doubleCheck () ()) visibilityProtocol .empty () ∧
      ¬ ImproperLocking independentDiscipline .empty :=
  ⟨observed_insufficient, lockContractEnforced_excludes_improperLocking (fun _ _ _ _ _ _ _ => trivial)⟩

end CWE.InitializationPlan
