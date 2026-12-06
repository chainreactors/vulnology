import Vulnology.CWE.DivisionOperands
import Vulnology.CWE.CWE682IncorrectCalculation

namespace CWE.Division

/-- One actual arithmetic call. Failure to produce a value is separate from an
observed value (including an explicitly observed error value of type V). -/
structure Call (Number Value : Type) where
  operands : Number × Number
  returned : Option Value

def Call.operation (call : Call N V) (zero : N → Prop) : Division Unit N :=
  fromOperands (fun _ => [call.operands]) zero

def Call.calculation (call : Call N V) (correct : V → Prop) (used : V → SensitiveUse → Prop) :
    Calculation Unit V :=
  Calculation.fromReturn call.returned correct used

theorem Call.zero_iff (call : Call N V) (zero : N → Prop) :
    DivideByZero (call.operation zero) () ↔ zero call.operands.2 := by
  simp [operation, Division.zero_iff]

theorem Call.wrong_result_used {call : Call N V} {zero : N → Prop} {correct used} {value use}
    (division : DivideByZero (call.operation zero) ())
    (completed : call.returned = some value)
    (violates : zero call.operands.2 → ¬ correct value) (consumed : used value use) :
    IncorrectCalculation (call.calculation correct used) () :=
  ⟨trivial, value, use, completed, violates ((call.zero_iff zero).mp division), consumed⟩

theorem Call.no_result_excludes {call : Call N V} {correct used} (absent : call.returned = none) :
    ¬ IncorrectCalculation (call.calculation correct used) () :=
  noReturnedValue_excludes_incorrectCalculation absent

end CWE.Division
