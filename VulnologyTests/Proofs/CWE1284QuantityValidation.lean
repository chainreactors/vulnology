import Vulnology.CWE.CWE1284QuantityValidation

namespace VulnologyTests.Proofs.CWE1284QuantityValidation

theorem case_1284_quantity_property_for_20 : (
open CWE in ∀ {I T : Type} (p : ProjectedValidation I T) (i : I), ImproperQuantityValidation p i ↔ ImproperInputValidation p.validation i
) :=
fun {_ _} _ _ => Iff.rfl

end VulnologyTests.Proofs.CWE1284QuantityValidation
