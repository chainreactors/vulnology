import VulnologyExamples.StrutsFrameworkExamples

namespace VulnologyTests.Proofs.StrutsFrameworkExamples

theorem case_106_no_input_surface : (
open CWE CWE.Struts.FrameworkExamples in ¬ StrutsValidationFrameworkNotUsed (⟨[],fun _ => []⟩ : CWE.Struts.FrameworkUse Unit Bool)
) :=
CWE.Struts.FrameworkExamples.noInputSurface

theorem case_106_alternative_framework : (
open CWE CWE.Struts.FrameworkExamples in ¬ StrutsValidationFrameworkNotUsed alternative
) :=
CWE.Struts.FrameworkExamples.usesAlternative

theorem case_106_unchecked_input : (
open CWE CWE.Struts.FrameworkExamples in StrutsValidationFrameworkNotUsed absent ∧ ∃ input, processes false input ∧ ¬ required input
) :=
CWE.Struts.FrameworkExamples.unchecked_reaches_operation

theorem case_106_independent_check : (
open CWE CWE.Struts.FrameworkExamples in StrutsValidationFrameworkNotUsed absent ∧ ∀ input, processes true input → required input
) :=
CWE.Struts.FrameworkExamples.independent_check

end VulnologyTests.Proofs.StrutsFrameworkExamples
