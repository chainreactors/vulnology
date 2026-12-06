import Vulnology.CWE.StrutsNameCollision

namespace VulnologyTests.Proofs.StrutsNameCollision

theorem case_102_to_694 : (
open CWE CWE.Struts in ∀ {S K F : Type} {forms : List (Form S K F)} {key : K} {C W : Type} {m : ResourceIdentifiers C W S K} {c w} (bad : StrutsDuplicateValidationForms forms key) (unique : m.requiresUnique c key) (possible : m.possible c w) (used : ∀ v ∈ forms, v.name = key → m.used c w v.site ∧ m.named c w v.site key), UseOfMultipleResourcesWithDuplicateIdentifier m c
) :=
fun bad unique possible used => CWE.Struts.resource_collision bad unique possible used

end VulnologyTests.Proofs.StrutsNameCollision
