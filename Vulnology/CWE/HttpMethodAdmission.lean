import Vulnology.CWE.HttpMethodAssurance
import Vulnology.Theories.BrowserOriginHeader

namespace CWE.HTTPMethod

/-- For this admission gate, a request that is refused never receives a
read-only classification. Keep every downstream reason for an admitted
request as a parameter; admission alone does not establish any effect. -/
def Protection.atAdmission (scope : R → Prop) (admit : R → String → Prop)
    (certify : R → String → Basis → Prop) : Protection R :=
  ⟨scope, fun r method basis => admit r method ∧ certify r method basis⟩

theorem refusal_excludes (scope : R → Prop) (admit : R → String → Prop)
    (certify : R → String → Basis → Prop) (refused : ∀ r, scope r → ¬ admit r "GET") :
    ¬ TrustingHTTPPermissionMethods (Protection.atAdmission scope admit certify) :=
  independent (fun r inside h => refused r inside h.1)

end CWE.HTTPMethod
