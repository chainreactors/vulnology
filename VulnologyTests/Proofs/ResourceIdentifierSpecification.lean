import Vulnology.CWE.ResourceIdentifierSpecification

namespace VulnologyTests.Proofs.ResourceIdentifierSpecification

theorem case_694_applicable_caller_requirement : (
open CWE in ∀ {C W R I S : Type} {m : ResourceIdentifiers C W R I} {c : C} (observed : C → W → I → Prop) (governs : C → I → CallerSpecification.Origin → S → Prop), UseOfMultipleResourcesWithDuplicateIdentifier m c → (∀ key w, m.requiresUnique c key → m.possible c w → m.Shares c w key → observed c w key ∧ ∃ origin spec, governs c key origin spec) → ImproperFollowingOfSpecificationByCaller (m.caller observed governs) c
) :=
CWE.ResourceIdentifiers.duplicate_resources_at_caller

theorem case_694_local_requirement_only : (
open CWE in ∀ {C W R I : Type} (m : ResourceIdentifiers C W R I) (observed : C → W → I → Prop) (c : C), ¬ ImproperFollowingOfSpecificationByCaller (m.caller observed (S := Unit) (fun _ _ _ _ => False)) c
) :=
CWE.ResourceIdentifiers.local_uniqueness_without_caller_requirement

end VulnologyTests.Proofs.ResourceIdentifierSpecification
