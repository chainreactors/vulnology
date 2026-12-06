import Vulnology.CWE.CWE369DivideByZero
import Vulnology.Theories.ObservedCall

namespace CWE.Division

/-- Each pair records one applied division in the selected invocation. -/
def fromOperands (calls : Request → List (Number × Number)) (zero : Number → Prop) :
    Division Request Number where
  inScope _ := True
  executed request n d := (n, d) ∈ calls request
  isZero := zero

theorem zero_iff {calls : Request → List (Number × Number)} {zero : Number → Prop} {request} :
    DivideByZero (fromOperands calls zero) request ↔
      ∃ operands ∈ calls request, zero operands.2 := by
  constructor
  · rintro ⟨_, n, d, call, divisor⟩
    exact ⟨(n, d), call, divisor⟩
  · rintro ⟨⟨n, d⟩, call, divisor⟩
    exact ⟨trivial, n, d, call, divisor⟩

end CWE.Division
