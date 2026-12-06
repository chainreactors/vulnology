import Vulnology.CWE.CWE1285IndexValidation

namespace VulnologyTests.Proofs.CWE1285IndexValidation

theorem case_1285_index_property_for_20 : (
open CWE in ∀ {I T : Type} (p : IndexValidation I T) (i : I), ImproperIndexValidation p i ↔ ImproperInputValidation p.validation i
) :=
fun {_ _} _ _ => Iff.rfl

end VulnologyTests.Proofs.CWE1285IndexValidation
