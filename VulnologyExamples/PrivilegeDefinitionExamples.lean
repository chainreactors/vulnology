import Vulnology.CWE.PrivilegeDefinitionModel
import Vulnology.CWE.PrivilegePolicy

namespace CWE.PrivilegeDefinitionExamples

open PrivilegePolicy

abbrev definition (run : Authorize) : PrivilegeDefinition Nat Nat Capability where
  inScope := fun _ => True
  background := fun _ _ => False
  properRecipient := fun actor right => right = actor
  combinable := fun _ _ _ => True
  allows := fun _ rights capability => ∃ grants : List Nat,
    (∀ right, right ∈ grants ↔ rights right) ∧ run grants capability = true
  intended := fun _ rights capability => rights (requiredRight capability)
  safe := fun _ capability => capability ≠ .exportData

theorem repaired_sound : (definition repaired).Sound := by
  intro actor rights capability ⟨grants, binding, allowed⟩
  exact Or.inl ((binding _).mp (of_decide_eq_true allowed))

theorem repaired_excludes_unsafe (actor) : ¬ UnsafePrivilegeDefinition (definition repaired) actor :=
  soundPrivilegeDefinition_excludes_unsafePrivilege repaired_sound actor

theorem repaired_excludes_chaining (actor) : ¬ PrivilegeChaining (definition repaired) actor :=
  soundPrivilegeDefinition_excludes_chaining repaired_sound actor

theorem unsafe_single_right : UnsafePrivilegeDefinition (definition unsafeSingle) 0 := by
  refine ⟨trivial, 0, .exportData, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨[0], by simp [definition, PrivilegeDefinition.With], rfl⟩
  · rintro ⟨grants, binding, allowed⟩
    have noRead : ¬ 0 ∈ grants := fun h => (binding 0).mp h
    have noExport : ¬ 2 ∈ grants := fun h => (binding 2).mp h
    simp [unsafeSingle, repaired, requiredRight, noRead, noExport] at allowed
  · simp [definition, PrivilegeDefinition.With, requiredRight]
  · exact fun safe => safe rfl

theorem unsafe_combination : PrivilegeChaining (definition unsafePair) 0 := by
  refine ⟨trivial, 0, 1, .exportData, by decide, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨[0, 1], by simp [definition, PrivilegeDefinition.WithPair], rfl⟩
  · rintro ⟨grants, binding, allowed⟩
    have noModify : ¬ 1 ∈ grants := by simpa [definition, PrivilegeDefinition.With] using (binding 1).mp
    have noExport : ¬ 2 ∈ grants := by simpa [definition, PrivilegeDefinition.With] using (binding 2).mp
    simp [unsafePair, repaired, requiredRight, noModify, noExport] at allowed
  · rintro ⟨grants, binding, allowed⟩
    have noRead : ¬ 0 ∈ grants := by simpa [definition, PrivilegeDefinition.With] using (binding 0).mp
    have noExport : ¬ 2 ∈ grants := by simpa [definition, PrivilegeDefinition.With] using (binding 2).mp
    simp [unsafePair, repaired, requiredRight, noRead, noExport] at allowed
  · rintro ⟨grants, binding, allowed⟩
    have noRead : ¬ 0 ∈ grants := fun h => (binding 0).mp h
    have noExport : ¬ 2 ∈ grants := fun h => (binding 2).mp h
    simp [unsafePair, repaired, requiredRight, noRead, noExport] at allowed
  · simp [definition, PrivilegeDefinition.WithPair, requiredRight]
  · exact fun safe => safe rfl

theorem combination_not_single_privilege (actor) :
    ¬ UnsafePrivilegeDefinition (definition unsafePair) actor := by
  rintro ⟨_, right, capability, _, ⟨grants, binding, allowed⟩, _, unintended, _⟩
  have noPair : ¬ (0 ∈ grants ∧ 1 ∈ grants) := by
    rintro ⟨read, modify⟩
    have first : 0 = right := by simpa [definition, PrivilegeDefinition.With] using (binding 0).mp read
    have second : 1 = right := by simpa [definition, PrivilegeDefinition.With] using (binding 1).mp modify
    have impossible : (0 : Nat) = 1 := first.trans second.symm
    cases impossible
  have noCombined : ¬ (capability = .exportData ∧ 0 ∈ grants ∧ 1 ∈ grants) := fun h => noPair h.2
  have reference : repaired grants capability = true := by simpa [unsafePair, noCombined] using allowed
  exact unintended ((binding _).mp (of_decide_eq_true reference))

theorem single_privilege_not_chaining (actor) :
    ¬ PrivilegeChaining (definition unsafeSingle) actor := by
  rintro ⟨_, first, second, capability, _, _, ⟨grants, binding, allowed⟩,
    noFirst, noSecond, _, unintended, _⟩
  by_cases expanded : capability = .exportData ∧ 0 ∈ grants
  · rcases expanded with ⟨rfl, read⟩
    have either : 0 = first ∨ 0 = second := by
      simpa [definition, PrivilegeDefinition.WithPair] using (binding 0).mp read
    rcases either with same | same
    · subst first
      exact noFirst ⟨[0], by simp [definition, PrivilegeDefinition.With], rfl⟩
    · subst second
      exact noSecond ⟨[0], by simp [definition, PrivilegeDefinition.With], rfl⟩
  · have reference : repaired grants capability = true := by simpa [unsafeSingle, expanded] using allowed
    exact unintended ((binding _).mp (of_decide_eq_true reference))

theorem noncombinable_not_chaining (run actor) :
    ¬ PrivilegeChaining { definition run with combinable := fun _ _ _ => False } actor := by
  rintro ⟨_, _, _, _, _, impossible, _⟩
  exact impossible

theorem no_proper_recipient_not_267 (run actor) :
    ¬ UnsafePrivilegeDefinition { definition run with properRecipient := fun _ _ => False } actor := by
  rintro ⟨_, _, _, impossible, _⟩
  exact impossible

theorem intended_unsafe_capability_not_267 (run actor) :
    ¬ UnsafePrivilegeDefinition { definition run with intended := fun _ _ _ => True } actor := by
  rintro ⟨_, _, _, _, _, _, wrong, _⟩
  exact wrong trivial

theorem safe_unintended_capability_not_267 (run actor) :
    ¬ UnsafePrivilegeDefinition { definition run with safe := fun _ _ => True } actor := by
  rintro ⟨_, _, _, _, _, _, _, dangerous⟩
  exact dangerous trivial

theorem ambient_capability_not_privilege_contribution (actor) :
    ¬ UnsafePrivilegeDefinition { definition unsafeSingle with allows := fun _ _ _ => True } actor := by
  rintro ⟨_, _, _, _, _, absent, _⟩
  exact absent trivial

theorem single_suffices_not_combination (actor) :
    ¬ PrivilegeChaining { definition unsafeSingle with allows := fun _ _ _ => True } actor := by
  rintro ⟨_, _, _, _, _, _, _, absent, _⟩
  exact absent trivial

end CWE.PrivilegeDefinitionExamples
