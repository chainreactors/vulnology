import Vulnology.CWE.ValidationOrderCore
import Vulnology.CWE.BehaviorOrder

namespace CWE.ValidationOrder

inductive Phase where | check | transform

variable {t : DataTransformation Request Value} (s : ValidationOrder t Moment)

/-- Preserve the original moments, actual executions and independently required
order when interpreting the same occurrence as product behavior. -/
def behaviors : ProductBehaviorOrder Request Moment Phase where
  inScope := s.validation.validation.Applies
  feasible := t.Applied
  performed r i
    | .check => i = s.checkedAt r ∧ ∃ d, s.validation.site.check r = some d
    | .transform => i = s.transformedAt r ∧ t.Applied r
  related r i j := (i = s.checkedAt r ∧ j = s.transformedAt r) ∨
    (i = s.transformedAt r ∧ j = s.checkedAt r)
  order _ := s.order
  correctOrder r before := s.requiresTransformFirst r → s.reliesOnPrecheck r →
    before (s.transformedAt r) (s.checkedAt r)

theorem decisive_implies_incorrectBehaviorOrder {r} (early : s.decisiveEarly r) :
    IncorrectBehaviorOrder s.behaviors := by
  obtain ⟨applies, applied, required, relies, checked, before⟩ := early
  refine ⟨r, s.checkedAt r, s.transformedAt r, .check, .transform, applies, applied, ?_,
    ⟨rfl, checked⟩, ⟨rfl, applied⟩, Or.inl ⟨rfl, rfl⟩, ?_⟩
  · intro same
    change s.order.before (s.checkedAt r) (s.transformedAt r) at before
    rw [same] at before
    exact s.order.irreflexive _ before
  · intro correct
    exact s.order.not_reverse before (correct required relies)

theorem early_implies_incorrectBehaviorOrder {p r} (early : EarlyValidation s p r) :
    IncorrectBehaviorOrder s.behaviors := s.decisive_implies_incorrectBehaviorOrder early.1

/-- Compare the actual gate decision against the required property of the
transformed output, while preserving the original validation site. -/
def outputValidation : InputValidation Request :=
  ⟨s.validation.site, fun r => t.required r (t.output r)⟩

theorem early_accepted_invalid_output {p r} (early : EarlyValidation s p r)
    (accepted : s.validation.site.check r = some true) (invalid : ¬ t.required r (t.output r)) :
    ImproperInputValidation s.outputValidation r := by
  refine ⟨early.1.1, fun correct => invalid ?_⟩
  exact Decision.accepted_implies_property correct accepted

end CWE.ValidationOrder
