import Vulnology.CWE.CalculationCore

/-! Complete algorithm correctness and actual path feasibility are approved
independently of specialized CWE classifications. One bad run is insufficient:
the same feasible path must be wrong on every actual scoped traversal. -/
namespace CWE

structure ControlFlowImplementation (Request : Type u) (Behavior : Type v) (Path : Type w) where
  calculation : Calculation Request Behavior
  follows : Request → Behavior → Path → Prop

def AlwaysIncorrectControlFlowImplementation
    (m : ControlFlowImplementation Request Behavior Path) : Prop :=
  ∃ path,
    (∃ request behavior, m.calculation.inScope request ∧ m.calculation.produced request behavior ∧
      m.follows request behavior path) ∧
    ∀ request behavior, m.calculation.inScope request → m.calculation.produced request behavior →
      m.follows request behavior path → ¬ m.calculation.correct request behavior

theorem correctImplementations_exclude_alwaysIncorrect
    {m : ControlFlowImplementation Request Behavior Path}
    (correct : ∀ request behavior, m.calculation.inScope request → m.calculation.produced request behavior →
      m.calculation.correct request behavior) : ¬ AlwaysIncorrectControlFlowImplementation m := by
  rintro ⟨path, ⟨request, behavior, scope, actual, follows⟩, wrong⟩
  exact wrong request behavior scope actual follows (correct request behavior scope actual)

/-! Block delimitation is a static source property. No executed path, changed
result, security use, or actual wrong output is required by CWE-483. Statement
values identify occurrences in the approved source region, not report labels. -/
structure BlockDelimitation (Occurrence : Type u) (Statement : Type v) where
  inScope : Occurrence → Prop
  sourceRegion : Occurrence → List Statement → Prop
  intendedBlock : Occurrence → List Statement → Prop
  explicitlyDelimited : Occurrence → List Statement → Prop

def IncorrectBlockDelimitation (m : BlockDelimitation Occurrence Statement) (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ statements,
    m.sourceRegion occurrence statements ∧ m.intendedBlock occurrence statements ∧
      2 ≤ statements.length ∧ ¬ m.explicitlyDelimited occurrence statements

end CWE
