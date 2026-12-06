import Vulnology.CWE.UiInteraction
import Vulnology.CWE.CWE440ExpectedBehaviorViolation

namespace CWE.UI

/-- The singleton projection retains the request's accepted alternatives and
the actual action at this occurrence. No performed action gives no witness. -/
def Interaction.behavior (e : Interaction C A) : SpecifiedBehavior.Model Unit Unit Unit A where
  inScope _ := True
  specified _ _ _ := True
  performs _ _ _ a := e.performed = some a
  conforms _ _ _ a := e.Accepts a

theorem wrong_iff_behavior (e : Interaction C A) :
    UIPerformsWrongAction e ↔ ExpectedBehaviorViolation e.behavior () := by
  constructor
  · intro wrong
    cases h : e.performed with
    | none => simp [UIPerformsWrongAction, h] at wrong
    | some a => exact ⟨trivial, (), (), a, trivial, h, by simpa [UIPerformsWrongAction, h] using wrong⟩
  · rintro ⟨_, _, _, a, _, performed, contrary⟩
    change e.performed = some a at performed
    simpa [UIPerformsWrongAction, performed] using contrary

theorem unsupported_implies_446 {e : Interaction C A} {cause : C → Prop}
    (unsupported : UnimplementedFeatureInUI e) (requiresImpl : e.configured = true → e.implemented = true)
    (belief : cause e.occurrence) : UIDiscrepancyForSecurityFeature e cause := by
  refine ⟨⟨unsupported.1, ?_⟩, belief⟩
  cases h : e.configured <;> simp_all [UnimplementedFeatureInUI]

theorem obsolete_implies_446 {e : Interaction C A} {cause : C → Prop}
    (old : ObsoleteFeatureInUI e) (security : e.security = true)
    (retired : e.obsolete = true → e.configured = false) (belief : cause e.occurrence) :
    UIDiscrepancyForSecurityFeature e cause := ⟨⟨security, retired old.1⟩, belief⟩

theorem wrong_implies_446 {e : Interaction C A} {cause : C → Prop}
    (wrong : UIPerformsWrongAction e) (security : e.security = true)
    (aligned : ∀ a, e.performed = some a → e.configured = true → e.Accepts a)
    (belief : cause e.occurrence) : UIDiscrepancyForSecurityFeature e cause := by
  obtain ⟨_, _, _, a, _, performed, contrary⟩ := (wrong_iff_behavior e).mp wrong
  refine ⟨⟨security, ?_⟩, belief⟩
  cases h : e.configured with
  | false => rfl
  | true => exact False.elim (contrary (aligned a performed h))

theorem children_without_belief :
    ∃ e : Interaction Unit Bool, UnimplementedFeatureInUI e ∧ ObsoleteFeatureInUI e ∧
      UIPerformsWrongAction e ∧ ¬ UIDiscrepancyForSecurityFeature e (fun _ => False) := by
  refine ⟨⟨(), true, [], some false, true, true, true, false, true, false, false⟩, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · exact fun h => h.2

end CWE.UI
