import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.PerformedValidation

namespace CWE.TypeValidation

/-- One required check on a received input. The expected nominal type comes
from the input contract, independently of both inference and the verdict. -/
structure ExactCheck (Tag : Type) where
  actual : Tag
  expected : Tag
  accepted : Bool

def ExactCheck.model (e : ExactCheck Tag) : TypeValidation Unit Tag where
  site := ValidationSite.performed (fun _ => e.accepted)
  infer _ := some e.actual
  expected _ tag := tag = e.expected

def ExactCheck.wrong [DecidableEq Tag] (e : ExactCheck Tag) : Bool :=
  e.accepted != decide (e.actual = e.expected)

theorem ExactCheck.wrong_iff [DecidableEq Tag] (e : ExactCheck Tag) :
    e.wrong = true ↔ ImproperTypeValidation e.model () := by
  change _ ↔ ImproperInputValidation e.model.validation ()
  rw [InputValidation.performed_iff (check := fun _ => e.accepted) rfl]
  by_cases same : e.actual = e.expected <;>
    cases verdict : e.accepted <;>
    simp [wrong, ExactCheck.model, TypeValidation.validation, same, verdict]

end CWE.TypeValidation
