import Vulnology.CWE.MeterTableIdentity

namespace VulnologyTests.Proofs.MeterTableIdentity

theorem case_462_repeated_target_without_collision : (
open CWE CWE.MeterTable in ∀ p : Policy, let r : Lookup := ⟨[(p.name, 0), (p.name, 0)], [0, 0], [21, 21]⟩; DuplicateKeyInAssociativeList r.entries ∧ ¬ UseOfMultipleResourcesWithDuplicateIdentifier (r.resources p) ()
) :=
open CWE CWE.MeterTable in repeated_target_without_resource_collision

end VulnologyTests.Proofs.MeterTableIdentity
