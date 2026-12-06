import Vulnology.CWE.UiInteraction
import Vulnology.CWE.CWE684SpecifiedFunctionality

namespace CWE.UI

/-- Actual and required configuration refer to the same feature and
occurrence. Publication of that requirement has a separate owner. -/
def Interaction.configurationBehavior (e : Interaction C A) :
    SpecifiedBehavior.Model C Unit Unit Bool where
  inScope c := c = e.occurrence ∧ e.security = true
  specified _ _ _ := True
  performs _ _ _ result := result = e.configured
  conforms _ _ _ result := result = true

theorem configuration_deviation_iff (e : Interaction C A) :
    ExpectedBehaviorViolation e.configurationBehavior e.occurrence ↔ Misconfigured e := by
  constructor
  · rintro ⟨⟨_, security⟩, _, _, result, _, performed, contrary⟩
    change result = e.configured at performed
    change ¬ result = true at contrary
    exact ⟨security, by cases h : e.configured <;> simp_all⟩
  · rintro ⟨security, failed⟩
    exact ⟨⟨rfl, security⟩, (), (), false, trivial, failed.symm, Bool.false_ne_true⟩

theorem discrepancy_implies_684 {e : Interaction C A} {cause : C → Prop}
    (m : SpecifiedBehavior.PublishedModel C Unit Unit Bool S) (spec : S)
    (discrepancy : UIDiscrepancyForSecurityFeature e cause)
    (same : m.behavior spec = e.configurationBehavior) (published : m.published e.occurrence spec) :
    IncorrectProvisionOfSpecifiedFunctionality m e.occurrence :=
  expected_behavior_violation_establishes_684_when_published published
    (same.symm ▸ (configuration_deviation_iff e).mpr discrepancy.1)

theorem discrepancy_without_publication :
    ∃ (e : Interaction Unit Bool) (m : SpecifiedBehavior.PublishedModel Unit Unit Unit Bool Unit),
      UIDiscrepancyForSecurityFeature e (fun _ => True) ∧ m.behavior () = e.configurationBehavior ∧
      ¬ IncorrectProvisionOfSpecifiedFunctionality m e.occurrence := by
  let e : Interaction Unit Bool := ⟨(), true, [], none, true, true, true, false, false, false, false⟩
  refine ⟨e, ⟨fun _ => e.configurationBehavior, fun _ _ => False⟩, ⟨by decide, trivial⟩, rfl, ?_⟩
  exact SpecifiedBehavior.unpublished_specifications_exclude_attribution (fun _ h => h)

end CWE.UI
