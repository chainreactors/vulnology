import Vulnology.CWE.StrutsBeanContract

namespace CWE.Struts.BeanExamples

def plain : BeanInheritance Nat := ⟨1,some 1,[1,0],[2,3]⟩
def derived : BeanInheritance Nat := ⟨4,some 4,[4,5,3,0],[2,3]⟩

theorem missing : StrutsFormBeanWithoutValidationClass plain := by
  simp [StrutsFormBeanWithoutValidationClass,BeanInheritance.validBase,plain]

theorem inherited : ¬ StrutsFormBeanWithoutValidationClass derived := by
  simp [StrutsFormBeanWithoutValidationClass,BeanInheritance.validBase,derived]

theorem noCallerDuty : ¬ ImproperFollowingOfSpecificationByCaller (plain.contract (fun _ => False)) () :=
  fun h => ((BeanInheritance.required_iff ..).mp h).2.elim (fun _ absent => absent)

end CWE.Struts.BeanExamples
