import Vulnology.CWE.ValidationFramework

namespace CWE.Struts

/-- Link the configuration to an actual omitted or nonconforming use of the
applicable framework at this occurrence. -/
theorem framework_use {I F U : Type} {defect : Prop} {m : ValidationFramework.Model I F U} {i f provider actual}
    (bad : defect) (received : m.received i) (provided : m.provided i provider f) (applies : m.applicable i f)
    (observed : m.observed i f actual) (failure : defect → ∀ u, actual = some u → ¬ m.proper i f u) :
    ImproperUseOfValidationFramework m i :=
  ⟨received,f,provider,actual,⟨provided,applies⟩,observed,fun ⟨u,eq,proper⟩ => failure bad u eq proper⟩

end CWE.Struts
