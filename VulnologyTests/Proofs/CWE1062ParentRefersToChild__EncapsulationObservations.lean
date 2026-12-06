import Vulnology.CWE.CWE1062ParentRefersToChild
import Vulnology.CWE.EncapsulationObservations

namespace VulnologyTests.Proofs.CWE1062ParentRefersToChild__EncapsulationObservations

theorem case_1062_to_1061_descendant_detail : (
open CWE CWE.Encapsulation in ∀ {C S D M : Type} [DecidableEq C] (hierarchy : DirectInheritance.Hierarchy C)
    (refs : List (ClassRelations.Reference C S)) (parent : C) (reveal : ClassRelations.Reference C S → Option (Detail D M))
    (policy : Detail D M → C → Prop),
  (∀ r ∈ refs, r.owner = parent → ∀ ancestors ∈ hierarchy.ancestors r.target, parent ∈ ancestors →
    ∃ d, reveal r = some d ∧ policy d r.owner) →
  ParentClassWithReferencesToChildClass hierarchy refs parent →
  InsufficientEncapsulation (Boundary.observed refs reveal (·.owner) policy)
) :=
open CWE in fun hierarchy refs parent reveal policy disclosure ⟨r, member, owner, ancestors, actual, contains⟩ => by
  obtain ⟨d, identified, hidden⟩ := disclosure r member owner ancestors actual contains
  exact ⟨d, r.owner, hidden, r, member, identified, rfl⟩

end VulnologyTests.Proofs.CWE1062ParentRefersToChild__EncapsulationObservations
