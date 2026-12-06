import Vulnology.CWE.MemberField
import Vulnology.CWE.MemberVisibility

namespace CWE.Struts

/-- A concrete field declaration in its owning product class. Package visibility is represented by none. -/
def NonPrivateFieldInUsedActionForm (used actionForm : Owner → Prop) (field : MemberField Owner)
    (visibility : Option Encapsulation.Visibility) : Prop :=
  used field.owner ∧ actionForm field.owner ∧ visibility ≠ some .privateAccess

end CWE.Struts
