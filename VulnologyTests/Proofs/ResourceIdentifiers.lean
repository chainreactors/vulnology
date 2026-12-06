import Vulnology.CWE.ResourceIdentifiers

namespace VulnologyTests.Proofs.ResourceIdentifiers

theorem case_694_unique_in_each_assignment : (
open CWE in ∀ {C W R I : Type} (m : ResourceIdentifiers C W R I) (c : C), (∀ key w, m.requiresUnique c key → m.possible c w → ∀ a b, m.used c w a → m.named c w a key → m.used c w b → m.named c w b key → a = b) → ¬ UseOfMultipleResourcesWithDuplicateIdentifier m c
) :=
CWE.unique_assignments_exclude_duplicate_resources

end VulnologyTests.Proofs.ResourceIdentifiers
