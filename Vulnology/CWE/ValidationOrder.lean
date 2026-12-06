import Vulnology.CWE.InputValidationProperties
import Vulnology.CWE.DataTransformation
import Vulnology.Theories.EventOrder

/-! The decisive validation and transformation operate on the same occurrence,
input and required property. `reliesOnPrecheck` means the output relies on that
check without an effective later check of the required output property. A
separate early format check does not acquire this meaning by timestamp alone. -/
namespace CWE

universe u v w

structure ValidationOrder {Request : Type u} {Value : Type v}
    (transformation : DataTransformation Request Value) (Moment : Type w) where
  validation : ProjectedValidation Request Value
  inputBinding : ∀ request, validation.extract request = transformation.input request
  scopeBinding : ∀ request, validation.site.inScope request ↔ transformation.inScope request
  propertyBinding : ∀ request value, validation.valid value ↔ transformation.required request value
  order : EventOrder.Strict Moment
  checkedAt : Request → Moment
  transformedAt : Request → Moment
  reliesOnPrecheck : Request → Prop
  requiresTransformFirst : Request → Prop

abbrev ValidationOrder.CheckBeforeTransform {t : DataTransformation Request Value}
    (sequence : ValidationOrder t Moment) (request : Request) : Prop :=
  sequence.order.before (sequence.checkedAt request) (sequence.transformedAt request)

theorem correctlyOrdered_excludes_earlyCheck {t : DataTransformation Request Value}
    {sequence : ValidationOrder t Moment} {request : Request}
    (correct : sequence.order.before (sequence.transformedAt request) (sequence.checkedAt request)) :
    ¬ sequence.CheckBeforeTransform request := sequence.order.not_reverse correct

end CWE
