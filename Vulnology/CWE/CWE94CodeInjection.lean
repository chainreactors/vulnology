import Vulnology.CWE.SpecialElementModel
import Vulnology.CWE.CWE116OutputEncoding
import Vulnology.CWE.CWE89SqlInjection

/-! CWE-94, Base. Externally influenced input changes the syntax or behavior
of a generated code segment. No execution observation is required. -/
namespace CWE

abbrev CodeInjection (c : CodeFlow Input Wire Meaning) (input : Input) : Prop :=
  InjectionInContext c.elements (fun input wire _ => c.reaches input wire (c.use input)) input

end CWE
