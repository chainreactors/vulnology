import Vulnology.CWE.StrutsBeanInheritance
import Vulnology.CWE.StrutsJavaClass
import Vulnology.CWE.StrutsRegisteredClass
import Vulnology.Theories.SourceInspectionRule

namespace CWE.Struts.BeanClassSource

abbrev Project := RegisteredClass.Project JavaClass.Report
abbrev Review := RegisteredClass.Review

inductive Error where
  | classInspection (reason : JavaClass.Error)
  | registeredClass (reason : RegisteredClass.Error)
  | unsupportedBean
  deriving DecidableEq

abbrev Evidence := BeanInheritance String

def rule : SourceInspection.Rule Project Review Error Evidence where
  inspect project source sr rr approval := do
    let r := project.receipt
    (JavaClass.inspect r source sr rr approval.reportRevision approval.compiler).mapError Error.classInspection
    let registered ← (approval.read r.qualified sr project.moduleXML project.moduleRevision).mapError Error.registeredClass
    if !r.isActionForm then throw .unsupportedBean
    return ⟨r.qualified,some registered,r.lineage,JavaClass.validatorRoots⟩
  meaning := StrutsFormBeanWithoutValidationClass
  decideMeaning e := by
    unfold StrutsFormBeanWithoutValidationClass BeanInheritance.validBase
    infer_instance

end CWE.Struts.BeanClassSource
