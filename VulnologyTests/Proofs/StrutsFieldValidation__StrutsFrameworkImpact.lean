import Vulnology.CWE.StrutsFieldValidation
import Vulnology.CWE.StrutsFrameworkImpact

namespace VulnologyTests.Proofs.StrutsFieldValidation__StrutsFrameworkImpact

theorem case_105_to_1173 : (
open CWE CWE.Struts in ∀ {S K F : Type} {b : Binding S K F} {field : F} {I Framework U : Type} {m : ValidationFramework.Model I Framework U} {i f provider actual} (bad : StrutsFormFieldWithoutValidator b field) (received : m.received i) (provided : m.provided i provider f) (applicable : m.applicable i f) (observed : m.observed i f actual) (failure : StrutsFormFieldWithoutValidator b field → ∀ u, actual = some u → ¬ m.proper i f u), ImproperUseOfValidationFramework m i
) :=
fun bad received provided applicable observed failure => CWE.Struts.framework_use bad received provided applicable observed failure

end VulnologyTests.Proofs.StrutsFieldValidation__StrutsFrameworkImpact
