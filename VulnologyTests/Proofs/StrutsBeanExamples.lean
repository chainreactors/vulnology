import VulnologyExamples.StrutsBeanExamples

namespace VulnologyTests.Proofs.StrutsBeanExamples

theorem case_104_transitive : (
open CWE CWE.Struts.BeanExamples in ¬ StrutsFormBeanWithoutValidationClass derived
) :=
CWE.Struts.BeanExamples.inherited

theorem case_104_without_573 : (
open CWE CWE.Struts.BeanExamples in StrutsFormBeanWithoutValidationClass plain ∧ ¬ ImproperFollowingOfSpecificationByCaller (plain.contract (fun _ => False)) ()
) :=
⟨CWE.Struts.BeanExamples.missing,CWE.Struts.BeanExamples.noCallerDuty⟩

end VulnologyTests.Proofs.StrutsBeanExamples
