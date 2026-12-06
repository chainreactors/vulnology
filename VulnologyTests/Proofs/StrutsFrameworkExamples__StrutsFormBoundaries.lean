import VulnologyExamples.StrutsFrameworkExamples
import Vulnology.CWE.StrutsFormBoundaries

namespace VulnologyTests.Proofs.StrutsFrameworkExamples__StrutsFormBoundaries

theorem case_106_without_20 : (
open CWE CWE.Struts.FrameworkExamples CWE.Struts.Examples in StrutsValidationFrameworkNotUsed CWE.Struts.FrameworkExamples.absent ∧ ¬ ImproperInputValidation independent ()
) :=
⟨CWE.Struts.FrameworkExamples.noUse, CWE.Struts.Examples.validInput⟩

end VulnologyTests.Proofs.StrutsFrameworkExamples__StrutsFormBoundaries
