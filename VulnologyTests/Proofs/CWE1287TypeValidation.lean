import Vulnology.CWE.CWE1287TypeValidation

namespace VulnologyTests.Proofs.CWE1287TypeValidation

theorem case_1287_type_property_for_20 : (
open CWE in ∀ {I T : Type} (p : TypeValidation I T) (i : I), ImproperTypeValidation p i ↔ ImproperInputValidation p.validation i
) :=
fun {_ _} _ _ => Iff.rfl

end VulnologyTests.Proofs.CWE1287TypeValidation
