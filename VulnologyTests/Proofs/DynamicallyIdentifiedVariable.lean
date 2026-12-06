import Vulnology.CWE.DynamicallyIdentifiedVariable

namespace VulnologyTests.Proofs.DynamicallyIdentifiedVariable

theorem case_914_static_binding : (
open CWE in ∀ {N R : Type} {a : CodeResourceAccess R} {identifies : N → R → Prop} {r : R} (fixed : ∀ n, ¬ identifies n r), ¬ ImproperControlOfDynamicallyIdentifiedVariables a identifies r
) :=
fun fixed => CWE.CodeResourceAccess.static_binding fixed

end VulnologyTests.Proofs.DynamicallyIdentifiedVariable
