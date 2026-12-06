import Vulnology.CWE.StrutsValidationSwitch
import Vulnology.CWE.StrutsFrameworkImpact

namespace VulnologyTests.Proofs.StrutsValidationSwitch__StrutsFrameworkImpact

theorem case_109_to_1173 : (
open CWE CWE.Struts in ∀ {d : Dispatch} {I Framework U : Type} {m : ValidationFramework.Model I Framework U} {i f provider actual} (bad : StrutsValidatorTurnedOff d) (received : m.received i) (provided : m.provided i provider f) (applicable : m.applicable i f) (observed : m.observed i f actual) (failure : StrutsValidatorTurnedOff d → ∀ u, actual = some u → ¬ m.proper i f u), ImproperUseOfValidationFramework m i
) :=
fun bad received provided applicable observed failure => CWE.Struts.framework_use bad received provided applicable observed failure

end VulnologyTests.Proofs.StrutsValidationSwitch__StrutsFrameworkImpact
