import VulnologyExamples.StrutsValidateExamples
import Vulnology.CWE.StrutsFormBoundaries

namespace VulnologyTests.Proofs.StrutsValidateExamples__StrutsFormBoundaries

theorem case_103_without_20 : (
open CWE CWE.Struts.ValidateExamples CWE.Struts.Examples in StrutsIncompleteValidateMethod missing ∧ ¬ ImproperInputValidation independent ()
) :=
⟨CWE.Struts.ValidateExamples.inherited_only,CWE.Struts.Examples.validInput⟩

end VulnologyTests.Proofs.StrutsValidateExamples__StrutsFormBoundaries
