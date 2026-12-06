import Vulnology.Mod.OutcomeReporting
import Vulnology.CWE.CWE684SpecifiedFunctionality

namespace VulnologyTests.Proofs.OutcomeReporting__CWE684SpecifiedFunctionality

theorem case_393_to_684_consumed_action_violates_the_published_response_contract : (
open CWE in ∀ {C R Status B Doc : Type} (m : OutcomeReporting C R Status B)
    (p : SpecifiedBehavior.PublishedModel C Unit R B Doc) c doc,
  p.published c doc → (m.inScope c → (p.behavior doc).inScope c) →
  (∀ r, m.executed c r → (p.behavior doc).specified c () r) →
  (∀ r s b, m.reported c r s → m.consumed c s b → (p.behavior doc).performs c () r b) →
  (∀ r b, (p.behavior doc).conforms c () r b → m.intended c r b) →
  WrongStatusCode m c → IncorrectProvisionOfSpecifiedFunctionality p c
) :=
open CWE in by
  rintro m p c doc public scope applies observed approved
    ⟨covered, r, s, b, _, ran, reported, _, consumed, _, wrong, _, _⟩
  exact expected_behavior_violation_establishes_684_when_published public
    ⟨scope covered, (), r, b, applies r ran, observed r s b reported consumed, fun ok => wrong (approved r b ok)⟩

end VulnologyTests.Proofs.OutcomeReporting__CWE684SpecifiedFunctionality
