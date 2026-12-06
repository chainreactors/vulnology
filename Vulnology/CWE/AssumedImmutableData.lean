import Vulnology.CWE.AssumedConstant

namespace CWE

/-- CWE-471. The feasible intervention changes the protected element itself. -/
def ModificationOfAssumedImmutableData (m : AssumedConstant I V) (adversarial : Prop)
    (effective : I → Option V) : Prop :=
  adversarial ∧ m.changed (fun i v => effective i = some v)

end CWE
