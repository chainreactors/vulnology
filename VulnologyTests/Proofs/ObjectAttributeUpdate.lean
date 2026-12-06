import Vulnology.CWE.ObjectAttributeUpdate

namespace VulnologyTests.Proofs.ObjectAttributeUpdate

theorem case_915_single_field : (
open CWE in ∀ {O F R : Type} {a : CodeResourceAccess R} {u : AttributeUpdate O F R} {o : O} {r : R} (single : ∀ f g, u.specifies o f → u.specifies o g → f = g), ¬ ImproperlyControlledModificationOfDynamicallyDeterminedObjectAttributes a u o r
) :=
fun single => CWE.AttributeUpdate.single_field single

end VulnologyTests.Proofs.ObjectAttributeUpdate
