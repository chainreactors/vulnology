import Vulnology.CWE.RegisterForecast
import Vulnology.CWE.FiniteRegister

namespace CWE.PrngRegister.Examples

def colors : Observations := ⟨[([3],6),([6],3)], fun _ => true,true⟩

def ordinary : RandomUse Unit Observations := ⟨fun _ => False, fun _ _ => True, fun _ _ => True⟩

theorem without_security_use :
    forecast colors true ∧ ¬ UseOfInsufficientlyRandomValues (use colors true) () ordinary := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_,_,relies,_,_⟩
  exact relies

end CWE.PrngRegister.Examples
