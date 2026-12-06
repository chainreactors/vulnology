import Vulnology.CWE.OwnershipModel

namespace CWE

/-- At a product assignment of the event's target, at least one owner explicitly
designated by that assignment is both effective and outside the intended
control sphere. Other owners may persist across a joint ownership update. -/
def IncorrectOwnershipAssignment (m : OwnershipManagement E P R)
    (designated : E → P → Prop) (event : E) : Prop :=
  m.inScope event ∧ m.reached event ∧ m.assigned event ∧
    ∃ owner, designated event owner ∧ m.actual event (m.target event) owner ∧
      ¬ m.allowed event (m.target event) owner

theorem incorrectAssignment_implies_improperOwnership
    {m : OwnershipManagement E P R} {designated event}
    (outside : IncorrectOwnershipAssignment m designated event) :
    ImproperOwnershipManagement m event := by
  obtain ⟨scope, reached, assigned, owner, _, actual, forbidden⟩ := outside
  exact ⟨scope, reached, Or.inl ⟨assigned, fun proper => forbidden (proper.1 owner actual)⟩⟩

theorem designatedOwnersWithinSphere_exclude_incorrectAssignment
    {m : OwnershipManagement E P R} {designated event}
    (within : ∀ owner, designated event owner → m.allowed event (m.target event) owner) :
    ¬ IncorrectOwnershipAssignment m designated event := by
  rintro ⟨_, _, _, owner, chosen, _, forbidden⟩
  exact forbidden (within owner chosen)

end CWE
