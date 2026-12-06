import Vulnology.CWE.CWE1289EquivalenceValidation
import Vulnology.CWE.PerformedValidation
import Vulnology.Theories.DataTransform

namespace CWE.EquivalenceValidation

/-- A returned selection is a performed admission. The approved resolver and
resource policy refer to the same input and namespace as the selector. -/
def selected (resolve : Input → Resource) (allowed : Resource → Prop)
    (select : Input → Option Resource) : EquivalenceValidation Input Resource where
  site := ValidationSite.performed (fun i => (select i).isSome)
  resolves i r := r = resolve i
  forbidden r := ¬ allowed r

theorem selected_iff (resolve : Input → Resource) (allowed : Resource → Prop)
    (select : Input → Option Resource) (i : Input) :
    ImproperEquivalenceValidation (selected resolve allowed select) i ↔
      ¬ ((select i).isSome = true ↔ allowed (resolve i)) := by
  classical
  change ImproperInputValidation (selected resolve allowed select).validation i ↔ _
  rw [InputValidation.performed_iff (check := fun x => (select x).isSome) rfl]
  simp [selected, EquivalenceValidation.validation]

theorem checked_after_resolution {resolve : Input → Resource} {allowed : Resource → Prop}
    [DecidablePred allowed] {select : Input → Option Resource}
    (checked : ∀ i, select i = DataTransform.transformThenValidate resolve allowed i) (i : Input) :
    ¬ ImproperEquivalenceValidation (selected resolve allowed select) i := by
  rw [selected_iff, checked]
  unfold DataTransform.transformThenValidate
  by_cases valid : allowed (resolve i) <;> simp [valid]

end CWE.EquivalenceValidation
