import Vulnology.Mod.OutcomeReporting
import Vulnology.Mod.ExceptionalHandling

namespace VulnologyTests.Proofs.OutcomeReporting__ExceptionalHandling

theorem case_393_to_703_consumed_status_mishandles_an_unusual_result : (
open CWE in ∀ {C R Status B : Type} (m : OutcomeReporting C R Status B) (p : ExceptionalConditionManagement C R B) c,
  (m.inScope c → p.handling.inScope c) →
  (∀ r s, m.executed c r → m.reported c r s → ¬ m.accurate c r s →
    p.handling.reached c ∧ p.handling.holds c r ∧ p.handling.unusual c r) →
  (∀ r s b, m.reported c r s → m.consumed c s b → p.handling.responded c r (some b)) →
  (∀ r b, p.handling.intended c r (some b) → m.intended c r b) →
  WrongStatusCode m c → ImproperExceptionalConditionManagement p c
) :=
open CWE in by
  rintro m p c scope condition observed intention
    ⟨covered, r, s, b, _, ran, reported, inaccurate, consumed, _, wrong, _, _⟩
  obtain ⟨reached, held, unusual⟩ := condition r s ran reported inaccurate
  exact improperExceptionalHandling_implies_improperExceptionalManagement
    ⟨scope covered, reached, r, some b, unusual, held, observed r s b reported consumed, fun ok => wrong (intention r b ok)⟩

end VulnologyTests.Proofs.OutcomeReporting__ExceptionalHandling
