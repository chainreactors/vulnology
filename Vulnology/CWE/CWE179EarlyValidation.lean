import Vulnology.CWE.InputValidationProperties
import Vulnology.CWE.DataTransformation
import Vulnology.Theories.EventOrder
import Vulnology.CWE.ValidationOrder

namespace CWE

/-- The output relies on a performed, premature check of this same input. -/
abbrev ValidationOrder.decisiveEarly {t : DataTransformation Request Value}
    (s : ValidationOrder t Moment) (r : Request) : Prop :=
  s.validation.validation.Applies r ∧ t.Applied r ∧ s.requiresTransformFirst r ∧ s.reliesOnPrecheck r ∧
    (∃ decision, s.validation.site.check r = some decision) ∧ s.CheckBeforeTransform r

/-- The host identifies the input/output relation of the protection mechanism
in force at this occurrence. It must account for the actual transformation
and admit a change, even if the particular input is already in normal form. -/
def EarlyValidation {t : DataTransformation Request Value} (s : ValidationOrder t Moment)
    (protection : Request → Value → Value → Prop) (r : Request) : Prop :=
  s.decisiveEarly r ∧ protection r (t.input r) (t.output r) ∧
    ∃ input output, protection r input output ∧ input ≠ output

theorem protectionFirst_excludes_earlyValidation {t : DataTransformation Request Value}
    {s : ValidationOrder t Moment} {p r}
    (first : s.order.before (s.transformedAt r) (s.checkedAt r)) : ¬ EarlyValidation s p r :=
  fun h => correctlyOrdered_excludes_earlyCheck first h.1.2.2.2.2.2

theorem identityProtection_excludes_earlyValidation {t : DataTransformation Request Value}
    {s : ValidationOrder t Moment} {p r} (identity : ∀ x y, p r x y → x = y) :
    ¬ EarlyValidation s p r := by
  rintro ⟨_, _, x, y, applied, changed⟩
  exact changed (identity x y applied)

end CWE
