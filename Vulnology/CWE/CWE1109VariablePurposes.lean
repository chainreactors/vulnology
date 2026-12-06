import Vulnology.Theories.DistinctValues

namespace CWE

/-- Both relations concern a resolved declaration in one code element. Task
and data identities may be entirely different types. -/
structure VariablePurposes (Element Binding TaskId Datum : Type) where
  controls : Element → Binding → TaskId → Prop
  stores : Element → Binding → Datum → Prop

def UseOfSameVariableForMultiplePurposes (m : VariablePurposes Element Binding TaskId Datum)
    (element : Element) (variableId : Binding) : Prop :=
  (∃ x y, m.controls element variableId x ∧ m.controls element variableId y ∧ x ≠ y) ∨
  (∃ x y, m.stores element variableId x ∧ m.stores element variableId y ∧ x ≠ y)

namespace VariablePurposes

/-- A complete inventory for a single binding in a single code element. -/
structure Inventory (Element Binding TaskId Datum : Type) where
  element : Element
  binding : Binding
  tasks : List TaskId
  instances : List Datum

def Inventory.model (i : Inventory Element Binding TaskId Datum) : VariablePurposes Element Binding TaskId Datum where
  controls element binding task := element = i.element ∧ binding = i.binding ∧ task ∈ i.tasks
  stores element binding datum := element = i.element ∧ binding = i.binding ∧ datum ∈ i.instances

def Inventory.check [DecidableEq TaskId] [DecidableEq Datum] (i : Inventory Element Binding TaskId Datum) : Bool :=
  DistinctValues.containsTwo i.tasks || DistinctValues.containsTwo i.instances

theorem Inventory.correct [DecidableEq TaskId] [DecidableEq Datum] (i : Inventory Element Binding TaskId Datum) :
    i.check = true ↔ UseOfSameVariableForMultiplePurposes i.model i.element i.binding := by
  simp only [Inventory.check, Bool.or_eq_true, DistinctValues.correct, UseOfSameVariableForMultiplePurposes,
    Inventory.model, true_and, eq_self]
  constructor
  · rintro (⟨x, hx, y, hy, diff⟩ | ⟨x, hx, y, hy, diff⟩)
    · exact Or.inl ⟨x, y, hx, hy, diff⟩
    · exact Or.inr ⟨x, y, hx, hy, diff⟩
  · rintro (⟨x, y, hx, hy, diff⟩ | ⟨x, y, hx, hy, diff⟩)
    · exact Or.inl ⟨x, hx, y, hy, diff⟩
    · exact Or.inr ⟨x, hx, y, hy, diff⟩

theorem Inventory.at_iff [DecidableEq TaskId] [DecidableEq Datum] (i : Inventory Element Binding TaskId Datum)
    (element : Element) (binding : Binding) :
    UseOfSameVariableForMultiplePurposes i.model element binding ↔
      element = i.element ∧ binding = i.binding ∧ i.check = true := by
  constructor
  · intro h
    have sameBinding : element = i.element ∧ binding = i.binding := by
      rcases h with ⟨_, _, first, _⟩ | ⟨_, _, first, _⟩ <;> exact ⟨first.1, first.2.1⟩
    obtain ⟨rfl, rfl⟩ := sameBinding
    exact ⟨rfl, rfl, i.correct.mpr h⟩
  · rintro ⟨rfl, rfl, check⟩
    exact i.correct.mp check

end VariablePurposes
end CWE
