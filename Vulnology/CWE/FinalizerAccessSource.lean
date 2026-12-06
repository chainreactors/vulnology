import Vulnology.Theories.Material
import Vulnology.CWE.FinalizerJavaReview
import Vulnology.CWE.PublicFinalizer
import Vulnology.Theories.SourceInspectionRule

namespace CWE.FinalizerJava

open JavaObjectMethod

structure AccessReview extends Review where
  mobileRuleApplies : Option Bool
  deriving Lean.FromJson

structure AccessReport extends Header where
  publicAccess : Bool
  deriving Lean.FromJson

def access : SourceInspection.Rule AccessReport AccessReview Error FinalizerAccess where
  inspect r source sr rr a := do
    (r.check "witness-java-finalizer-declaration/1" source sr rr (some a.toApproval)).mapError Error.compiler
    a.checkProduct r.method
    let applies ← CheckedInput.require .unknownApplicability a.mobileRuleApplies
    return ⟨r.method.role == .finalizer, r.publicAccess, applies⟩
  meaning := PublicFinalizerInMobileCode
  decideMeaning _ := inferInstance

end CWE.FinalizerJava
