import Vulnology.CWE.Decision
import Vulnology.CWE.ReturnValueCheck

/-! CWE-252, Base. A completed call returns a value requiring a check, but that
value is not checked. An error or downstream unsafe action need not have occurred.
Not every pure function result requires an error check. -/
namespace CWE

abbrev UncheckedReturnValue (m : ReturnValueCheck Call Value) (call : Call) : Prop :=
  m.inScope call ∧ ∃ value, m.returned call = some value ∧
    m.requiresCheck call value ∧ m.check call value = none

end CWE
