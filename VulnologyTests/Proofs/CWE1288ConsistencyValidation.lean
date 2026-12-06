import Vulnology.CWE.CWE1288ConsistencyValidation

namespace VulnologyTests.Proofs.CWE1288ConsistencyValidation

theorem case_1288_consistency_property_for_20 : (
open CWE in ∀ {I T : Type} (p : ProjectedValidation I (List T)) (i : I), ImproperConsistencyValidation p i ↔ ImproperInputValidation p.validation i
) :=
fun {_ _} _ _ => Iff.rfl

end VulnologyTests.Proofs.CWE1288ConsistencyValidation
