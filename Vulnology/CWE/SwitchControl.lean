/-! Static default coverage and actual unintended switch fallthrough are
different contracts. Neither a diagnostic label nor a missing break alone
establishes execution of multiple condition-associated code regions. -/
namespace CWE

structure MultipleConditionExpression (Occurrence : Type u) (Condition : Type v) where
  inScope : Occurrence → Prop
  conditions : Occurrence → List Condition → Prop
  hasDefault : Occurrence → Prop

def MissingDefaultCase (m : MultipleConditionExpression Occurrence Condition)
    (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ conditions,
    m.conditions occurrence conditions ∧ 2 ≤ conditions.length ∧ ¬ m.hasDefault occurrence

structure SwitchExecution (Occurrence : Type u) (Input : Type v) (Branch : Type w) where
  inScope : Occurrence → Prop
  approvedInput : Occurrence → Input → Prop
  executed : Occurrence → Input → List Branch → Prop
  containsCode : Branch → Prop
  omittedBreak : Branch → Prop
  intendedStop : Occurrence → Branch → Prop

def OmittedBreakInSwitch (m : SwitchExecution Occurrence Input Branch)
    (occurrence : Occurrence) : Prop :=
  m.inScope occurrence ∧ ∃ input earlier first next suffix,
    m.approvedInput occurrence input ∧
    m.executed occurrence input (earlier ++ first :: next :: suffix) ∧
    first ≠ next ∧ m.containsCode first ∧ m.containsCode next ∧
    m.omittedBreak first ∧ m.intendedStop occurrence first

end CWE
