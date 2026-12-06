import Vulnology.CWE.ResourceIdentifiers

namespace CWE.IdentifierAssignmentExamples

/-- Both resources are used. Each can have the name in a separate state; the
second scenario optionally allows both to hold it at the same time. -/
abbrev alternatives (joint : Bool) : ResourceIdentifiers Unit Bool Bool Unit where
  possible := fun _ _ => True
  used := fun _ _ _ => True
  named := fun _ w r _ => r = w ∨ (w = true ∧ joint = true)
  requiresUnique := fun _ _ => True

theorem separate_states : ¬ UseOfMultipleResourcesWithDuplicateIdentifier (alternatives false) () := by
  apply unique_assignments_exclude_duplicate_resources
  intro key w _ _ a b _ first _ second
  have ha : a = w := by simpa [alternatives] using first
  have hb : b = w := by simpa [alternatives] using second
  exact ha.trans hb.symm

theorem possible_joint_state : UseOfMultipleResourcesWithDuplicateIdentifier (alternatives true) () :=
  ⟨(), true, trivial, trivial, false, true, by decide, trivial, Or.inr ⟨rfl, rfl⟩, trivial, Or.inl rfl⟩

end CWE.IdentifierAssignmentExamples
