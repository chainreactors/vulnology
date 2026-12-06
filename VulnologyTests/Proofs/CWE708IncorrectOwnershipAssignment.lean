import Vulnology.CWE.CWE708IncorrectOwnershipAssignment

namespace VulnologyTests.Proofs.CWE708IncorrectOwnershipAssignment

theorem case_708_implies_282 : (
open CWE in ∀ {E P R : Type} {m : OwnershipManagement E P R} {designated : E → P → Prop} {event}, IncorrectOwnershipAssignment m designated event → ImproperOwnershipManagement m event
) :=
@CWE.incorrectAssignment_implies_improperOwnership

theorem case_708_within_sphere : (
open CWE in ∀ {E P R : Type} {m : OwnershipManagement E P R} {designated : E → P → Prop} {event}, (∀ owner, designated event owner → m.allowed event (m.target event) owner) → ¬ IncorrectOwnershipAssignment m designated event
) :=
@CWE.designatedOwnersWithinSphere_exclude_incorrectAssignment

end VulnologyTests.Proofs.CWE708IncorrectOwnershipAssignment
