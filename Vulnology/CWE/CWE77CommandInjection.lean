import Vulnology.CWE.SpecialElementModel
import Vulnology.CWE.CWE116OutputEncoding

/-! CWE-77, Class. Command languages include protocols and products other
than OS shells. Command-execution impact alone is not this root cause. -/
namespace CWE

abbrev CommandInjection (c : CommandFlow Input Wire Meaning) (input : Input) : Prop :=
  InjectionInContext c.elements
    (fun input wire outcome => c.interpretCommand (c.language input) wire outcome) input

end CWE
