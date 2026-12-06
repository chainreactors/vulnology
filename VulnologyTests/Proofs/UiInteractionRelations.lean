import Vulnology.CWE.UiInteractionRelations

namespace VulnologyTests.Proofs.UiInteractionRelations

theorem case_449_request_specification : (
open CWE CWE.UI in ∀ {C A : Type} (e : Interaction C A), UIPerformsWrongAction e ↔ ExpectedBehaviorViolation e.behavior ()
) :=
@CWE.UI.wrong_iff_behavior

theorem case_446_children_without_causal_evidence : (
open CWE CWE.UI in ∃ e : Interaction Unit Bool, UnimplementedFeatureInUI e ∧ ObsoleteFeatureInUI e ∧ UIPerformsWrongAction e ∧ ¬ UIDiscrepancyForSecurityFeature e (fun _ => False)
) :=
CWE.UI.children_without_belief

theorem case_447_security_configuration : (
open CWE CWE.UI in ∀ {C A : Type} {e : Interaction C A} {cause : C → Prop}, UnimplementedFeatureInUI e → (e.configured = true → e.implemented = true) → cause e.occurrence → UIDiscrepancyForSecurityFeature e cause
) :=
@CWE.UI.unsupported_implies_446

theorem case_448_security_configuration : (
open CWE CWE.UI in ∀ {C A : Type} {e : Interaction C A} {cause : C → Prop}, ObsoleteFeatureInUI e → e.security = true → (e.obsolete = true → e.configured = false) → cause e.occurrence → UIDiscrepancyForSecurityFeature e cause
) :=
@CWE.UI.obsolete_implies_446

theorem case_449_security_configuration : (
open CWE CWE.UI in ∀ {C A : Type} {e : Interaction C A} {cause : C → Prop}, UIPerformsWrongAction e → e.security = true → (∀ a, e.performed = some a → e.configured = true → e.Accepts a) → cause e.occurrence → UIDiscrepancyForSecurityFeature e cause
) :=
@CWE.UI.wrong_implies_446

end VulnologyTests.Proofs.UiInteractionRelations
