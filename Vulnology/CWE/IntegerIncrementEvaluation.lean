import Vulnology.CWE.IntegerIncrement
import Vulnology.CWE.IntegerEvaluation

namespace CWE.IntegerIncrement

/-- Shared deterministic cyclic interpretation. Occurrence and intended result
policy are supplied independently; syntax is not an occurrence witness. -/
abbrev wrapping (range : IntegerRange) (before amount : Int)
    (approved : Int → Option Int → Prop) (occurred : Bool := true) (used : Bool := false) :
    IntegerIncrement Unit where
  integer := (IntegerEvaluation.wrapping range approved used).reindex (fun _ => before + amount)
  before := fun _ => before
  amount := fun _ => amount
  incremented := fun _ => occurred = true
  undefined := fun _ => False
  exactIncrement := fun _ => rfl

end CWE.IntegerIncrement
