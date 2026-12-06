import Vulnology.CWE.IndexableBufferAccess
import Vulnology.CWE.BufferAccessSource

namespace CWE.BufferAccessSource

/-- Both endpoints of the same intended buffer are checked after one successful
source inspection. A negative assessment refers to this observation. -/
def Evidence.outside (evidence : Evidence) : Bool :=
  evidence.crossed .beforeStart || evidence.crossed .afterEnd

theorem Evidence.outside_iff (evidence : Evidence) :
    evidence.outside = true ↔ IncorrectAccessOfIndexableResource evidence.model.indexed () := by
  rw [incorrectIndexableAccess_iff_improperBufferBounds, improperBounds_iff_before_or_after]
  simpa only [outside, Bool.or_eq_true] using
    or_congr (evidence.crossed_iff .beforeStart) (evidence.crossed_iff .afterEnd)

def assessIndexed (report : MemoryAccessSource.Report) (input : Input)
    (approval : Option Approval) (environment : Option Environment) : Except Failure Bool :=
  (inspect report input approval environment).map Evidence.outside

def executeIndexed (report : MemoryAccessSource.Report) (input : Input)
    (approval : Option Approval) (environment : Option Environment)
    (history : List (AuditedEvaluation.Audit (Except Failure Bool))) :=
  AuditedEvaluation.record id input.occurrence (assessIndexed report input approval environment) history

theorem indexed_positive_iff (report input approval environment) :
    assessIndexed report input approval environment = .ok true ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧
        IncorrectAccessOfIndexableResource evidence.model.indexed () :=
  CheckedAssessment.positive_iff _ _ _ Evidence.outside_iff

theorem indexed_negative_iff (report input approval environment) :
    assessIndexed report input approval environment = .ok false ↔
      ∃ evidence, inspect report input approval environment = .ok evidence ∧
        ¬ IncorrectAccessOfIndexableResource evidence.model.indexed () :=
  CheckedAssessment.negative_iff _ _ _ Evidence.outside_iff

theorem indexed_preserves_error (report input approval environment reason) :
    assessIndexed report input approval environment = .error reason ↔
      inspect report input approval environment = .error reason :=
  CheckedAssessment.error_iff _ _ _

end CWE.BufferAccessSource
