import VulnologyExamples.StrutsValidateExamples

namespace VulnologyTests.Proofs.StrutsValidateExamples

theorem case_103_inherited : (
open CWE CWE.Struts.ValidateExamples in StrutsIncompleteValidateMethod missing
) :=
CWE.Struts.ValidateExamples.inherited_only

theorem case_103_different_signature : (
open CWE CWE.Struts.ValidateExamples in StrutsIncompleteValidateMethod overload
) :=
CWE.Struts.ValidateExamples.other_signature

theorem case_103_delegated : (
open CWE CWE.Struts.ValidateExamples in ¬ StrutsIncompleteValidateMethod proper
) :=
CWE.Struts.ValidateExamples.delegated

theorem case_103_without_573 : (
open CWE CWE.Struts.ValidateExamples in StrutsIncompleteValidateMethod missing ∧ ¬ ImproperFollowingOfSpecificationByCaller (missing.contract (fun _ => False)) ()
) :=
⟨CWE.Struts.ValidateExamples.inherited_only,CWE.Struts.ValidateExamples.no_duty⟩

end VulnologyTests.Proofs.StrutsValidateExamples
