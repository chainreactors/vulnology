import Vulnology.Theories.DataTransform
import Vulnology.CWE.DataTransformation

/-! CWE-182, Base. Actual filtering reduces the same data into an output that
violates the expected boundary property. Neither an unchanged unsafe value nor
a reduction to a safe value establishes this collapse. -/
namespace CWE

abbrev UnsafeDataCollapse (f : DataFilter Request Value) (request : Request) : Prop :=
  f.transformation.inScope request ∧ f.transformation.Applied request ∧
    f.reduces request (f.transformation.input request) (f.transformation.output request) ∧
      ¬ f.transformation.required request (f.transformation.output request)

theorem safeFilterOutputs_exclude_unsafeCollapse {f : DataFilter Request Value}
    (safe : ∀ request, f.transformation.inScope request → f.transformation.Applied request →
      f.transformation.required request (f.transformation.output request)) (request : Request) :
    ¬ UnsafeDataCollapse f request := by
  rintro ⟨scope, applied, _, wrong⟩
  exact wrong (safe request scope applied)

theorem unsafeCollapse_changes_data {f : DataFilter Request Value} {request : Request}
    (h : UnsafeDataCollapse f request) :
    f.transformation.input request ≠ f.transformation.output request :=
  f.reductionChanges request _ _ h.2.2.1

end CWE
