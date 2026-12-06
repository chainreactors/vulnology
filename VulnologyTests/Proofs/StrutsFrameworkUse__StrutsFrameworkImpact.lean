import Vulnology.CWE.StrutsFrameworkUse
import Vulnology.CWE.StrutsFrameworkImpact

namespace VulnologyTests.Proofs.StrutsFrameworkUse__StrutsFrameworkImpact

theorem case_106_to_1173 : (
open CWE CWE.Struts in ∀ {S G I F U : Type} {app : FrameworkUse S G} {m : ValidationFramework.Model I F U} {i f provider actual}, StrutsValidationFrameworkNotUsed app → m.received i → m.provided i provider f → m.applicable i f → m.observed i f actual → (StrutsValidationFrameworkNotUsed app → ∀ u, actual = some u → ¬ m.proper i f u) → ImproperUseOfValidationFramework m i
) :=
fun bad received supplied applies observed failure => CWE.Struts.framework_use bad received supplied applies observed failure

end VulnologyTests.Proofs.StrutsFrameworkUse__StrutsFrameworkImpact
