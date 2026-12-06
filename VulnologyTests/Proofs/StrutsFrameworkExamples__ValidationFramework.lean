import VulnologyExamples.StrutsFrameworkExamples
import Vulnology.CWE.ValidationFramework

namespace VulnologyTests.Proofs.StrutsFrameworkExamples__ValidationFramework

theorem case_106_without_1173 : (
open CWE CWE.Struts.FrameworkExamples in StrutsValidationFrameworkNotUsed absent ∧ ¬ ImproperUseOfValidationFramework (ValidationFramework.one false (none : Option Unit) (fun _ => True)) ()
) :=
⟨CWE.Struts.FrameworkExamples.noUse, fun h => Bool.noConfusion ((CWE.ValidationFramework.one_iff _ _ _).mp h).1⟩

end VulnologyTests.Proofs.StrutsFrameworkExamples__ValidationFramework
