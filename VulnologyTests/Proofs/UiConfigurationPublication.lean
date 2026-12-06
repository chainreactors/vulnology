import Vulnology.CWE.UiConfigurationPublication

namespace VulnologyTests.Proofs.UiConfigurationPublication

theorem case_446_configuration_deviation : (
open CWE CWE.UI in ∀ {C A : Type} (e : Interaction C A), ExpectedBehaviorViolation e.configurationBehavior e.occurrence ↔ Misconfigured e
) :=
@CWE.UI.configuration_deviation_iff

theorem case_446_published_requirement : (
open CWE CWE.UI in ∀ {C A S : Type} {e : Interaction C A} {cause : C → Prop} (m : SpecifiedBehavior.PublishedModel C Unit Unit Bool S) (spec : S), UIDiscrepancyForSecurityFeature e cause → m.behavior spec = e.configurationBehavior → m.published e.occurrence spec → IncorrectProvisionOfSpecifiedFunctionality m e.occurrence
) :=
@CWE.UI.discrepancy_implies_684

theorem case_446_unpublished_requirement : (
open CWE CWE.UI in ∃ (e : Interaction Unit Bool) (m : SpecifiedBehavior.PublishedModel Unit Unit Unit Bool Unit), UIDiscrepancyForSecurityFeature e (fun _ => True) ∧ m.behavior () = e.configurationBehavior ∧ ¬ IncorrectProvisionOfSpecifiedFunctionality m e.occurrence
) :=
CWE.UI.discrepancy_without_publication

end VulnologyTests.Proofs.UiConfigurationPublication
