import Vulnology.CWE.UiInteraction

namespace VulnologyTests.Proofs.UiInteraction

theorem case_446_feedback_causation : (
open CWE CWE.UI in ∀ {C A : Type} (e : Interaction C A), (∀ cause, UIDiscrepancyForSecurityFeature e cause ↔ cause e.occurrence) ↔ Misconfigured e
) :=
@CWE.ui_causal_condition_iff

theorem case_446_configuration_exclusion : (
open CWE CWE.UI in ∀ {C A : Type} (e : Interaction C A), (∀ cause, ¬ UIDiscrepancyForSecurityFeature e cause) ↔ ¬ Misconfigured e
) :=
@CWE.ui_excluded_iff

theorem case_449_missing_action : (
open CWE CWE.UI in ¬ UIPerformsWrongAction (⟨(), true, [], none, true, true, true, false, true, false, false⟩ : Interaction Unit Bool)
) :=
by decide

theorem case_449_allowed_alternative : (
open CWE CWE.UI in ¬ UIPerformsWrongAction (⟨(), true, [false], some false, true, true, true, true, false, false, true⟩ : Interaction Unit Bool)
) :=
by decide

end VulnologyTests.Proofs.UiInteraction
