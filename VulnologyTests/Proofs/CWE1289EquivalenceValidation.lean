import Vulnology.CWE.CWE1289EquivalenceValidation

namespace VulnologyTests.Proofs.CWE1289EquivalenceValidation

theorem case_1289_equivalence_property_for_20 : (
open CWE in ∀ {I T : Type} (p : EquivalenceValidation I T) (i : I), ImproperEquivalenceValidation p i ↔ ImproperInputValidation p.validation i
) :=
fun {_ _} _ _ => Iff.rfl

end VulnologyTests.Proofs.CWE1289EquivalenceValidation
