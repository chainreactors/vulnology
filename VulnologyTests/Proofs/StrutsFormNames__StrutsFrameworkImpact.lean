import Vulnology.CWE.StrutsFormNames
import Vulnology.CWE.StrutsFrameworkImpact

namespace VulnologyTests.Proofs.StrutsFormNames__StrutsFrameworkImpact

theorem case_102_to_1173 : (
open CWE CWE.Struts in ∀ {S K F : Type} {forms : List (Form S K F)} {key : K} {I Framework U : Type} {m : ValidationFramework.Model I Framework U} {i f provider actual} (bad : StrutsDuplicateValidationForms forms key) (received : m.received i) (provided : m.provided i provider f) (applicable : m.applicable i f) (observed : m.observed i f actual) (failure : StrutsDuplicateValidationForms forms key → ∀ u, actual = some u → ¬ m.proper i f u), ImproperUseOfValidationFramework m i
) :=
fun bad received provided applicable observed failure => CWE.Struts.framework_use bad received provided applicable observed failure

end VulnologyTests.Proofs.StrutsFormNames__StrutsFrameworkImpact
