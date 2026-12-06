import Vulnology.CWE.HandlingStandardObservation

namespace VulnologyTests.Proofs.HandlingStandardObservation

theorem case_544_to_755_observed_handler_at_outstanding_site : (
open CWE CWE.HandlingStandard in ∀ {Site Standard Method Condition Reply : Type} {inspection : Inspection Site Standard Method}
      {standard : Standard} {site : Site} {receipts : Site → Option (Receipt Condition Method Reply)}
      {unusual : Site → Condition → Prop} {receipt : Receipt Condition Method Reply},
    MissingStandardizedErrorHandling inspection.code () →
    inspection.approved standard → inspection.handles site →
    (∀ other, other ≠ site → inspection.handles other →
      ∃ method, inspection.installed other = some method ∧ inspection.permits standard other method) →
    receipts site = some receipt → inspection.installed site = some receipt.handler →
    unusual site receipt.condition →
    ImproperExceptionalConditionHandling (observation inspection standard receipts unusual) site
) :=
@CWE.HandlingStandard.missingStandardAtObservedHandler

theorem case_544_and_755_observed_method_outside_approved_standard : (
open CWE CWE.HandlingStandard CWE.HandlingStandard.Examples in MissingStandardizedErrorHandling inspection.code () ∧ ImproperExceptionalConditionHandling (handling (actual false false)) false
) :=
open CWE CWE.HandlingStandard CWE.HandlingStandard.Examples in ⟨inconsistent, recordedNonstandardHandler⟩

theorem case_544_other_site_responds_with_approved_method : (
open CWE CWE.HandlingStandard CWE.HandlingStandard.Examples in MissingStandardizedErrorHandling inspection.code () ∧ ¬ ImproperExceptionalConditionHandling (handling (actual true true)) true
) :=
open CWE CWE.HandlingStandard CWE.HandlingStandard.Examples in ⟨inconsistent, observedPermittedHandler rfl⟩

theorem case_544_unobserved_site_gives_no_response : (
open CWE CWE.HandlingStandard CWE.HandlingStandard.Examples in MissingStandardizedErrorHandling inspection.code () ∧ ¬ ImproperExceptionalConditionHandling (handling (actual true true)) false
) :=
open CWE CWE.HandlingStandard CWE.HandlingStandard.Examples in by
  refine ⟨inconsistent, ?_⟩
  rintro ⟨_, receipt, _⟩
  obtain ⟨r, impossible⟩ := receipt
  cases impossible

theorem case_544_runtime_override_uses_approved_method : (
open CWE CWE.HandlingStandard CWE.HandlingStandard.Examples in MissingStandardizedErrorHandling inspection.code () ∧ ¬ ImproperExceptionalConditionHandling (handling (actual false true)) false
) :=
open CWE CWE.HandlingStandard CWE.HandlingStandard.Examples in ⟨inconsistent, observedPermittedHandler rfl⟩

end VulnologyTests.Proofs.HandlingStandardObservation
