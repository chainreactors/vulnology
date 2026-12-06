import Vulnology.CWE.ErrorHandlingPolicyModel
import Vulnology.Mod.ExceptionalHandling

namespace VulnologyTests.Proofs.ErrorHandlingPolicyModel__ExceptionalHandling

theorem case_392_to_755_required_failure_signal_in_the_actual_response : (
open CWE in ∀ {C R A : Type} (m : ErrorReplyReporting C R A) (h : ExceptionalConditionHandling C R A) c,
  (m.inScope c → h.inScope c) → (∀ r, m.executed c r → h.reached c ∧ h.holds c r) →
  (∀ r, m.encounteredError r → h.unusual c r) → (∀ r a, m.returned c r a → h.responded c r (some a)) →
  (∀ r a, m.encounteredError r → h.intended c r (some a) → m.indicatesFailure a = some true) →
  MissingReportOfErrorCondition m c → ImproperExceptionalConditionHandling h c
) :=
open CWE in by
  rintro m h c scope reached exceptional observed signals ⟨covered, r, a, ran, error, returned, missing⟩
  obtain ⟨entered, held⟩ := reached r ran
  refine ⟨scope covered, entered, r, some a, exceptional r error, held, observed r a returned, ?_⟩
  intro approved
  exact Bool.noConfusion (Option.some.inj (missing.symm.trans (signals r a error approved)))

end VulnologyTests.Proofs.ErrorHandlingPolicyModel__ExceptionalHandling
