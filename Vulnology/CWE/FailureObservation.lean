import Vulnology.CWE.ExceptionalCondition

namespace CWE.ExceptionalConditions

/-- One reached site and one identified failure; occurrence and classification
are independent of the response chosen by either code or design. -/
def observed (occurred unusual : Bool) : ExceptionalConditions Unit Unit where
  inScope _ := True
  reached _ := True
  holds _ _ := occurred = true
  unusual _ _ := unusual = true

end CWE.ExceptionalConditions
