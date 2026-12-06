import Vulnology.CWE.ValidationOrderCore
import Vulnology.Mod.DataTransformation
import Vulnology.CWE.CWE1284QuantityValidation
import Vulnology.CWE.CWE1285IndexValidation
import Vulnology.CWE.CWE1286SyntaxValidation
import Vulnology.CWE.CWE1287TypeValidation
import Vulnology.CWE.CWE1288ConsistencyValidation
import Vulnology.CWE.CWE1289EquivalenceValidation
import Vulnology.CWE.CWE180ValidateBeforeCanonicalize

/-! CWE-181, Variant. The decisive pre-filter check accepts data that satisfies
the required property, but this same filtering occurrence makes its output
invalid and the product relies on the old check. No invalid output is inferred
from order alone. -/
namespace CWE

abbrev ValidateBeforeFilter (f : DataFilter Request Value)
    (sequence : ValidationOrder f.transformation Moment) (request : Request) : Prop :=
  sequence.validation.validation.Applies request ∧ f.transformation.Applied request ∧
    sequence.reliesOnPrecheck request ∧ sequence.CheckBeforeTransform request ∧
      sequence.validation.site.check request = some true ∧
        f.transformation.required request (f.transformation.input request) ∧
          ¬ f.transformation.required request (f.transformation.output request)

theorem validateBeforeFilter_with_reduction_implies_unsafeCollapse
    {f : DataFilter Request Value} {sequence : ValidationOrder f.transformation Moment}
    {request : Request} (h : ValidateBeforeFilter f sequence request)
    (reduction : f.reduces request (f.transformation.input request) (f.transformation.output request)) :
    UnsafeDataCollapse f request :=
  ⟨(sequence.scopeBinding request).mp h.1.1, h.2.1, reduction, h.2.2.2.2.2.2⟩

theorem filterFirst_excludes_validateBeforeFilter
    {f : DataFilter Request Value} {sequence : ValidationOrder f.transformation Moment}
    {request : Request}
    (correct : sequence.order.before (sequence.transformedAt request) (sequence.checkedAt request)) :
    ¬ ValidateBeforeFilter f sequence request :=
  fun h => correctlyOrdered_excludes_earlyCheck correct h.2.2.2.1

theorem filtering_with_protection_implies_earlyValidation
    {f : DataFilter Request Value} {s : ValidationOrder f.transformation Moment} {r p}
    (early : ValidateBeforeFilter f s r) (required : s.requiresTransformFirst r)
    (bound : p r (f.transformation.input r) (f.transformation.output r)) : EarlyValidation s p r := by
  obtain ⟨applies, applied, relies, before, check, valid, invalid⟩ := early
  refine ⟨⟨applies, applied, required, relies, ⟨true, check⟩, before⟩, bound, _, _, bound, ?_⟩
  intro same
  exact invalid (same ▸ valid)

end CWE
