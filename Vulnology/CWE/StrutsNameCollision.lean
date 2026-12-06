import Vulnology.CWE.StrutsFormNames
import Vulnology.CWE.ResourceIdentifiers

namespace CWE.Struts

theorem resource_collision {S K F C W : Type} {forms : List (Form S K F)} {key : K} {m : ResourceIdentifiers C W S K} {c w}
    (duplicate : StrutsDuplicateValidationForms forms key) (unique : m.requiresUnique c key) (possible : m.possible c w)
    (used : ∀ v ∈ forms, v.name = key → m.used c w v.site ∧ m.named c w v.site key) :
    UseOfMultipleResourcesWithDuplicateIdentifier m c := by
  obtain ⟨a,ha,b,hb,distinct,an,bn⟩ := duplicate
  exact ⟨key,w,unique,possible,a.site,b.site,distinct,(used a ha an).1,(used a ha an).2,used b hb bn⟩

end CWE.Struts
