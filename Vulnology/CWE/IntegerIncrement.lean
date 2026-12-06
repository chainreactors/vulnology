import Vulnology.CWE.Calculation

/-! An actual increment of the same bounded value. The numeric calculation owns
representation, exact result, actual production and independent correctness.
Known undefined evaluation is distinct from a rejected or unobserved result. -/
namespace CWE

structure IntegerIncrement (Request : Type u) where
  integer : IntegerCalculation Request
  before : Request → Int
  amount : Request → Int
  incremented : Request → Prop
  undefined : Request → Prop
  exactIncrement : ∀ request, integer.exact request = before request + amount request

/-- A defined cyclic result or independently known undefined evaluation.
`none` by itself never establishes the latter. -/
def IntegerIncrement.WrappedResult (m : IntegerIncrement Request) (request : Request) : Option Int → Prop
  | some value => value = (m.integer.representation request).wrap (m.integer.exact request)
  | none => m.undefined request

end CWE
