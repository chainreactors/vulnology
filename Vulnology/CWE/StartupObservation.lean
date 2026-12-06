import Vulnology.CWE.FailureObservation
import Vulnology.CWE.CWE455FailedStartup

namespace CWE.StartupFailure

def observed (failed relevant : Bool) (actual : StartupResponse A) : StartupFailure Unit Unit A where
  toExceptionalConditions := ExceptionalConditions.observed failed true
  initializing _ := True
  securityRelevant _ _ := relevant = true
  responded _ _ r := r = actual

theorem observed_iff (failed relevant : Bool) (actual : StartupResponse A) :
    NonExitOnFailedInitialization (observed failed relevant actual) () ↔
      failed = true ∧ relevant = true ∧ actual = .continued [] := by
  simp [NonExitOnFailedInitialization, NonExitOnFailedInitializationAt, observed, ExceptionalConditions.observed, eq_comm]

end CWE.StartupFailure
