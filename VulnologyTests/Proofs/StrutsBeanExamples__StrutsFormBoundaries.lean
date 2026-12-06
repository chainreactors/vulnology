import VulnologyExamples.StrutsBeanExamples
import Vulnology.CWE.StrutsFormBoundaries

namespace VulnologyTests.Proofs.StrutsBeanExamples__StrutsFormBoundaries

theorem case_104_without_20 : (
open CWE CWE.Struts.BeanExamples CWE.Struts.Examples in StrutsFormBeanWithoutValidationClass plain ∧ ¬ ImproperInputValidation independent ()
) :=
⟨CWE.Struts.BeanExamples.missing,CWE.Struts.Examples.validInput⟩

end VulnologyTests.Proofs.StrutsBeanExamples__StrutsFormBoundaries
